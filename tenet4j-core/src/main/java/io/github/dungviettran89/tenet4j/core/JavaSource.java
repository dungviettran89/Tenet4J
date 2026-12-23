// SPDX-License-Identifier: Apache-2.0
package io.github.dungviettran89.tenet4j.core;

import com.sun.source.tree.ClassTree;
import com.sun.source.tree.CompilationUnitTree;
import com.sun.source.tree.Tree;
import com.sun.source.util.JavacTask;
import com.sun.source.util.TreePath;
import com.sun.source.util.Trees;
import java.math.BigInteger;
import java.util.ArrayList;
import java.util.HashSet;
import java.util.List;
import java.util.Set;
import javax.lang.model.element.Element;
import javax.lang.model.element.ElementKind;
import javax.lang.model.element.ExecutableElement;
import javax.lang.model.element.Modifier;
import javax.lang.model.element.TypeElement;
import javax.lang.model.element.VariableElement;
import javax.lang.model.type.TypeKind;
import javax.lang.model.type.TypeMirror;
import javax.lang.model.util.ElementFilter;
import javax.lang.model.util.Elements;
import javax.lang.model.util.Types;

/** One Java file that the JDK compiler has parsed and typed. */
final class JavaSource {
    private static final Set<String> UNBOXED =
        Set.of("java.lang.Integer", "java.lang.Long", "java.lang.Double", "java.lang.Boolean");

    private final CompilationUnitTree unit;
    private final Trees trees;
    private final Elements elements;
    private final Types types;

    private final JmlScanner scanner;

    /**
     * @param positions the task that parsed {@code unit}
     * @param task the task that typed the program. It is another one for a {@code .jml} file, which is only parsed.
     */
    JavaSource(JavacTask positions, JavacTask task, CompilationUnitTree unit, JmlScanner scanner) {
        this.unit = unit;
        this.scanner = scanner;
        this.trees = Trees.instance(positions);
        this.elements = task.getElements();
        this.types = task.getTypes();
    }

    /** The words in a method and its contract. */
    Set<String> namesIn(Contract contract) {
        int start = start(contract.tree());
        List<JmlScanner.Comment> comments = scanner.before(start);
        int from = comments.isEmpty() ? start : comments.getFirst().start();
        return words(scanner.code.substring(from, end(contract.tree())) + " " + scanner.jml.substring(from, end(contract.tree())));
    }

    Set<String> namesIn(Jml.Clause clause) {
        return words(scanner.jml.substring(clause.position(), scanner.jml.indexOf(';', lastPosition(clause.condition()))));
    }

    private static int lastPosition(Jml.Expr expression) {
        return switch (expression) {
            case Jml.Binary b -> lastPosition(b.right());
            case Jml.Unary u -> lastPosition(u.body());
            case Jml.Quantified q -> lastPosition(q.body());
            default -> expression.position();
        };
    }

    private static Set<String> words(String text) {
        return new HashSet<>(List.of(text.split("[^A-Za-z0-9_$]+")));
    }

    boolean isStatic(Element element) {
        return element != null && (element.getModifiers().contains(Modifier.STATIC) || element.getKind() == ElementKind.ENUM_CONSTANT);
    }

    /** Whether no subclass can replace the method. */
    boolean isFixed(ExecutableElement method) {
        return method.getKind() == ElementKind.CONSTRUCTOR
            || method.getModifiers().stream().anyMatch(Set.of(Modifier.STATIC, Modifier.PRIVATE, Modifier.FINAL)::contains)
            || method.getEnclosingElement().getModifiers().contains(Modifier.FINAL);
    }

    /** The primitive type of Integer, Long, Double and Boolean, and every other type itself. */
    TypeMirror unboxed(TypeMirror type) {
        return type.getKind() == TypeKind.DECLARED && UNBOXED.contains(type.toString()) ? types.unboxedType(type) : type;
    }

    List<VariableElement> enumConstants(TypeElement type) {
        return ElementFilter.fieldsIn(type.getEnclosedElements()).stream()
            .filter(f -> f.getKind() == ElementKind.ENUM_CONSTANT).toList();
    }

    TypeMirror exception(String name) {
        return elements.getTypeElement(name).asType();
    }

    int start(Tree tree) {
        return (int) trees.getSourcePositions().getStartPosition(unit, tree);
    }

    /** Whether the offset lies in the class, but in none of its members. */
    boolean isDirectlyIn(ClassTree type, int position) {
        return start(type) <= position && position < end(type) && type.getMembers().stream()
            .noneMatch(m -> start(m) >= 0 && start(m) <= position && position < end(m));
    }

    int end(Tree tree) {
        return (int) trees.getSourcePositions().getEndPosition(unit, tree);
    }

    Element element(TreePath path) {
        return trees.getElement(path);
    }

    TypeMirror type(TreePath path) {
        return trees.getTypeMirror(path);
    }

    Tree tree(Element element) {
        return trees.getTree(element);
    }

    TypeElement superclass(TypeElement type) {
        return types.asElement(type.getSuperclass()) instanceof TypeElement parent ? parent : null;
    }

    boolean isSubtype(TypeMirror type, TypeMirror of) {
        return types.isSubtype(type, of);
    }

    /** The exception type that a contract names, as the file would see it. */
    TypeMirror exception(ExecutableElement method, String name, int position) {
        TypeElement type = type(method, name);
        if (type == null || !types.isSubtype(type.asType(), exception("java.lang.Throwable"))) {
            throw new ContractException(position, "Unknown exception type in a contract: " + name);
        }
        return type.asType();
    }

    /** The class that a name means in this file, or null. */
    private TypeElement type(ExecutableElement method, String name) {
        String owner = ((TypeElement) method.getEnclosingElement()).getQualifiedName().toString();
        List<String> candidates = new ArrayList<>(List.of(owner + "." + name));
        unit.getImports().stream().filter(i -> !i.isStatic()).map(i -> i.getQualifiedIdentifier().toString())
            .filter(i -> i.endsWith("." + name)).forEach(candidates::add);
        candidates.addAll(List.of(elements.getPackageOf(method).getQualifiedName() + "." + name, "java.lang." + name, name));
        return candidates.stream().map(elements::getTypeElement).filter(t -> t != null).findFirst().orElse(null);
    }

    /** A constant of the class or of Integer, Long and Double, or an enum constant. Null if there is none. */
    Value constant(ExecutableElement method, String name) {
        int dot = name.lastIndexOf('.');
        TypeElement owner = (TypeElement) method.getEnclosingElement();
        if (dot >= 0 && !owner.getSimpleName().contentEquals(name.substring(0, dot))) {
            owner = type(method, name.substring(0, dot));
            if (owner == null) {
                return null;
            }
        }
        for (VariableElement field : ElementFilter.fieldsIn(owner.getEnclosedElements())) {
            if (!field.getSimpleName().contentEquals(name.substring(dot + 1))) {
                continue;
            }
            if (field.getKind() == ElementKind.ENUM_CONSTANT) {
                return new Value.Num(Formula.number(BigInteger.valueOf(enumConstants(owner).indexOf(field))));
            }
            return switch (field.getConstantValue()) {
                case Integer i -> new Value.Num(Formula.number(BigInteger.valueOf(i)));
                case Long l -> new Value.Num(Formula.number(BigInteger.valueOf(l)));
                case Double d -> new Value.Real(Reals.literal(d));
                case Boolean b -> new Value.Truth(b ? Formula.TRUE : Formula.FALSE);
                case null, default -> null;
            };
        }
        return null;
    }
}
