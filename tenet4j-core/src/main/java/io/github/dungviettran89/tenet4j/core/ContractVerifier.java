// SPDX-License-Identifier: Apache-2.0
package io.github.dungviettran89.tenet4j.core;

import com.sun.source.tree.ClassTree;
import com.sun.source.tree.CompilationUnitTree;
import com.sun.source.tree.DoWhileLoopTree;
import com.sun.source.tree.EnhancedForLoopTree;
import com.sun.source.tree.ForLoopTree;
import com.sun.source.tree.MethodTree;
import com.sun.source.tree.Tree;
import com.sun.source.tree.WhileLoopTree;
import com.sun.source.util.JavacTask;
import com.sun.source.util.TreePathScanner;
import io.github.dungviettran89.tenet4j.antt.Antt;
import java.io.IOException;
import java.io.StringWriter;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.stream.Collectors;
import java.util.stream.Stream;
import javax.lang.model.element.ExecutableElement;
import javax.lang.model.element.TypeElement;
import javax.lang.model.element.VariableElement;
import javax.lang.model.util.ElementFilter;
import javax.tools.Diagnostic;
import javax.tools.DiagnosticCollector;
import javax.tools.JavaCompiler;
import javax.tools.JavaFileObject;
import javax.tools.SimpleJavaFileObject;
import javax.tools.StandardJavaFileManager;
import javax.tools.ToolProvider;

/** Proves the JML contracts of a set of Java sources with AnTT. */
public final class ContractVerifier {
    /**
     * @param sourceRoots the folders that hold the Java sources
     * @param classpath what the sources are compiled against, and their own compiled classes
     * @param proofs the folder of hand-written AnTT lemmas; it need not exist
     * @param library the folder of {@code .jml} files with contracts for classes of libraries; it need not exist
     * @param work a folder for generated files and AnTT's cache
     */
    public record Request(List<Path> sourceRoots, List<Path> classpath, Path proofs, Path library, Path work) { }

    /** A Java file with JML comments. */
    private record Unit(Path file, JmlScanner scanner, JavaSource source, CompilationUnitTree tree) { }

    private record Checked(Unit unit, Contract contract, List<Obligation> obligations) { }

    private final Map<ExecutableElement, Contract> contracts = new LinkedHashMap<>();
    private final Map<Contract, Unit> origins = new IdentityHashMap<>();
    /** The {@code static invariant} clauses of each class, by its name. */
    private final Map<String, List<Jml.Clause>> invariants = new HashMap<>();
    private JavacTask task;

    private final Antt antt;
    private final List<Report.Problem> problems = new ArrayList<>();
    private final List<String> warnings = new ArrayList<>();

    private ContractVerifier(Antt antt) {
        this.antt = antt;
    }

    public static Report verify(Antt antt, Request request) throws IOException, InterruptedException {
        return new ContractVerifier(antt).run(request);
    }

    private Report run(Request request) throws IOException, InterruptedException {
        List<Unit> units = read(request);
        units.forEach(this::attach);
        if (task != null) {
            readLibrary(request.library());
        }
        // A contract that could not be read must not count as "nothing to prove".
        if (!problems.isEmpty()) {
            return new Report(List.of(), List.of(), problems, warnings);
        }
        AnttProject project = new AnttProject(antt, request.work(), request.proofs());
        CallGraph graph = new CallGraph(contracts);
        List<Checked> checked = new ArrayList<>();
        Set<String> assumed = new LinkedHashSet<>();
        ObligationGenerator.Contracts program = new ObligationGenerator.Contracts() {
            @Override
            public Contract of(ExecutableElement method) {
                return contracts.get(method);
            }

            @Override
            public boolean isRecursive(ExecutableElement caller, ExecutableElement callee) {
                return graph.reaches(callee, caller);
            }

            @Override
            public List<Jml.Clause> staticInvariants(TypeElement type) {
                List<Jml.Clause> clauses = invariants.getOrDefault(type.getQualifiedName().toString(), List.of());
                if (!clauses.isEmpty()) {
                    assumed.add("the static invariants of " + type.getQualifiedName());
                }
                return clauses;
            }

            @Override
            public void assumeUnchanged(VariableElement array) {
                assumed.add("that nothing writes the array " + array.getEnclosingElement() + "." + array);
            }
        };
        for (Contract contract : contracts.values()) {
            if (contract.assumed()) {
                // A contract of a library counts when a proof uses it.
                if (contract.path() != null) {
                    assumed.add("the contract of " + typeName(contract) + "." + contract.display());
                }
                continue;
            }
            Unit unit = origins.get(contract);
            try {
                ObligationGenerator generator = new ObligationGenerator(contract, program,
                    (of, logic) -> project.function(typeName(of), logic));
                checked.add(new Checked(unit, contract, generator.generate()));
                generator.calls().stream().map(contracts::get).filter(Contract::assumed)
                    .forEach(c -> assumed.add("the contract of " + typeName(c) + "." + c.display()));
            } catch (ContractException e) {
                problem(unit, e.position(), contract.display() + ": " + e.getMessage());
            } catch (Unsupported e) {
                problem(unit, e.position(), contract.display() + ": Tenet4J does not support " + e.getMessage());
            }
        }
        if (!problems.isEmpty() || checked.isEmpty()) {
            return new Report(List.of(), List.copyOf(assumed), problems, warnings);
        }
        prove(project, checked);
        List<Report.Method> proved = problems.isEmpty() ? checked.stream().map(c -> new Report.Method(
            typeName(c.contract), c.contract.display(), c.obligations.size(),
            (int) c.obligations.stream().filter(o -> project.hasLemma(typeName(c.contract), o.name())).count())).toList()
            : List.of();
        return new Report(proved, List.copyOf(assumed), problems, warnings);
    }

    private static String typeName(Contract contract) {
        return contract.element().getEnclosingElement().toString();
    }

    private void problem(Unit unit, int position, String message) {
        problems.add(new Report.Problem(unit.file, line(unit, position), message, null, null));
    }

    private static long line(Unit unit, int position) {
        return unit.tree.getLineMap().getLineNumber(position);
    }

    // ---- Reading Java

    private List<Unit> read(Request request) throws IOException {
        Map<Path, JmlScanner> scanners = new LinkedHashMap<>();
        for (Path root : request.sourceRoots()) {
            if (!Files.isDirectory(root)) {
                continue;
            }
            try (Stream<Path> files = Files.walk(root.toAbsolutePath().normalize())) {
                for (Path file : files.filter(f -> f.toString().endsWith(".java")).sorted().toList()) {
                    String text = Files.readString(file);
                    JmlScanner scanner = text.contains("@") ? new JmlScanner(text) : null;
                    if (scanner != null && !scanner.comments.isEmpty()) {
                        scanners.put(file, scanner);
                    }
                }
            }
        }
        if (scanners.isEmpty()) {
            return List.of();
        }
        JavaCompiler compiler = ToolProvider.getSystemJavaCompiler();
        if (compiler == null) {
            throw new IOException("Tenet4J needs a JDK. This Java runtime has no compiler.");
        }
        DiagnosticCollector<JavaFileObject> diagnostics = new DiagnosticCollector<>();
        StandardJavaFileManager files = compiler.getStandardFileManager(diagnostics, null, StandardCharsets.UTF_8);
        List<String> options = List.of("-proc:none", "-implicit:none",
            "-classpath", join(request.classpath()), "-sourcepath", join(request.sourceRoots()));
        task = (JavacTask) compiler.getTask(new StringWriter(), files, diagnostics, options, null,
            files.getJavaFileObjectsFromPaths(scanners.keySet()));
        List<Unit> units = new ArrayList<>();
        for (CompilationUnitTree tree : task.parse()) {
            Path file = Path.of(tree.getSourceFile().toUri());
            units.add(new Unit(file, scanners.get(file), new JavaSource(task, task, tree, scanners.get(file)), tree));
        }
        task.analyze();
        for (Diagnostic<? extends JavaFileObject> d : diagnostics.getDiagnostics()) {
            if (d.getKind() == Diagnostic.Kind.ERROR) {
                problems.add(new Report.Problem(d.getSource() == null ? null : Path.of(d.getSource().toUri()),
                    d.getLineNumber(), d.getMessage(null), null, null));
            }
        }
        return problems.isEmpty() ? units : List.of();
    }

    /**
     * Reads the contracts of library classes. A {@code .jml} file looks like the source of the class, with the
     * signatures alone.
     */
    private void readLibrary(Path folder) throws IOException {
        if (!Files.isDirectory(folder)) {
            return;
        }
        List<Path> paths;
        try (Stream<Path> files = Files.walk(folder.toAbsolutePath().normalize())) {
            paths = files.filter(f -> f.toString().endsWith(".jml")).sorted().toList();
        }
        for (Path path : paths) {
            String text = Files.readString(path);
            DiagnosticCollector<JavaFileObject> diagnostics = new DiagnosticCollector<>();
            JavaFileObject file = new SimpleJavaFileObject(java.net.URI.create("string:///"
                    + path.getFileName().toString().replace(".jml", ".java")), JavaFileObject.Kind.SOURCE) {
                @Override
                public CharSequence getCharContent(boolean ignoreEncodingErrors) {
                    return text;
                }
            };
            JavacTask parser = (JavacTask) ToolProvider.getSystemJavaCompiler()
                .getTask(new StringWriter(), null, diagnostics, List.of("-proc:none"), null, List.of(file));
            for (CompilationUnitTree tree : parser.parse()) {
                JmlScanner scanner = new JmlScanner(text);
                Unit unit = new Unit(path, scanner, new JavaSource(parser, task, tree, scanner), tree);
                for (Diagnostic<? extends JavaFileObject> d : diagnostics.getDiagnostics()) {
                    problems.add(new Report.Problem(path, d.getLineNumber(), d.getMessage(null), null, null));
                }
                for (Tree type : tree.getTypeDecls()) {
                    if (type instanceof ClassTree declared) {
                        attachLibrary(unit, declared, tree.getPackageName() == null ? "" : tree.getPackageName() + ".");
                    }
                }
            }
        }
    }

    private void attachLibrary(Unit unit, ClassTree declared, String prefix) {
        TypeElement type = task.getElements().getTypeElement(prefix + declared.getSimpleName());
        if (type == null) {
            // A module that does not use the class.
            return;
        }
        for (Tree member : declared.getMembers()) {
            if (!(member instanceof MethodTree method) || unit.scanner.before(unit.source.start(method)).isEmpty()) {
                continue;
            }
            List<String> wanted = method.getParameters().stream().map(p -> simpleName(p.getType().toString())).toList();
            List<ExecutableElement> matches = ElementFilter.methodsIn(type.getEnclosedElements()).stream()
                .filter(e -> e.getSimpleName().contentEquals(method.getName()))
                .filter(e -> e.getParameters().stream().map(p -> simpleName(p.asType().toString())).toList().equals(wanted))
                .toList();
            if (matches.size() != 1) {
                problem(unit, unit.source.start(method), type + " has no method " + method.getName() + wanted);
                continue;
            }
            // The contract names the parameters as the .jml file does. The class file may have other names or none.
            try {
                Jml.MethodSpec spec = parser(unit, unit.scanner.before(unit.source.start(method))).method();
                Contract contract = new Contract(unit.source, matches.getFirst(), method, null, spec.cases(), Map.of(), true);
                if (contracts.putIfAbsent(contract.element(), contract) != null) {
                    problem(unit, unit.source.start(method), contract.display() + " has two contracts");
                }
                origins.put(contract, unit);
            } catch (ContractException e) {
                problem(unit, e.position(), e.getMessage());
            }
        }
    }

    private static String simpleName(String type) {
        String erased = type.replaceAll("@\\S+ ", "").replaceAll("<.*>", "").replace("...", "[]");
        return erased.substring(erased.lastIndexOf('.') + 1);
    }

    private static String join(List<Path> paths) {
        return paths.stream().map(Path::toString).collect(Collectors.joining(java.io.File.pathSeparator));
    }

    /** Finds the contract of each method and loop. A JML comment that belongs to neither is a problem. */
    private void attach(Unit unit) {
        Set<JmlScanner.Comment> used = new HashSet<>();
        for (JmlScanner.Comment comment : unit.scanner.comments) {
            // An annotation in code that is commented out, and the marks of code formatters.
            if (unit.scanner.source.startsWith("//@formatter:", comment.start())
                    || unit.scanner.source.substring(comment.start(), comment.end()).matches("//@[A-Z][\\s\\S]*")) {
                used.add(comment);
                warnings.add(unit.file + ":" + line(unit, comment.start()) + ": this comment is not read as JML");
            }
        }
        for (int start : unit.scanner.conditional) {
            warnings.add(unit.file + ":" + line(unit, start) + ": JML for another tool. Tenet4J does not read it");
        }
        Set<JmlScanner.Comment> ignored = Set.copyOf(used);
        Set<JmlScanner.Comment> taken = new HashSet<>();
        new TreePathScanner<Void, Map<Tree, Jml.LoopSpec>>() {
            private List<JmlScanner.Comment> before(Tree tree) {
                List<JmlScanner.Comment> comments = new ArrayList<>(unit.scanner.before(unit.source.start(tree)));
                comments.removeAll(ignored);
                comments.removeAll(taken);
                used.addAll(comments);
                return comments;
            }

            @Override
            public Void visitClass(ClassTree tree, Map<Tree, Jml.LoopSpec> outer) {
                String name = String.valueOf(unit.source.element(getCurrentPath()));
                for (JmlScanner.Comment comment : unit.scanner.comments) {
                    if (used.contains(comment) || !unit.source.isDirectlyIn(tree, comment.start())) {
                        continue;
                    }
                    attempt(() -> {
                        if (parser(unit, List.of(comment)).isInvariant()) {
                            used.add(comment);
                            taken.add(comment);
                            invariants.computeIfAbsent(name, n -> new ArrayList<>())
                                .addAll(parser(unit, List.of(comment)).staticInvariants());
                        }
                    });
                }
                return super.visitClass(tree, null);
            }

            @Override
            public Void visitMethod(MethodTree tree, Map<Tree, Jml.LoopSpec> outer) {
                Map<Tree, Jml.LoopSpec> loops = new IdentityHashMap<>();
                super.visitMethod(tree, loops);
                List<JmlScanner.Comment> comments = unit.source.start(tree) < 0 ? List.of() : before(tree);
                if (!comments.isEmpty()) {
                    attempt(() -> {
                        Jml.MethodSpec spec = parser(unit, comments).method();
                        Contract contract = new Contract(unit.source, (ExecutableElement) unit.source.element(getCurrentPath()),
                            tree, getCurrentPath(), spec.cases(), loops, spec.assumed() || tree.getBody() == null);
                        contracts.put(contract.element(), contract);
                        origins.put(contract, unit);
                    });
                } else if (!loops.isEmpty()) {
                    problem(unit, unit.source.start(tree), "A loop has a contract, but its method has none");
                }
                return null;
            }

            private void loop(Tree tree, Map<Tree, Jml.LoopSpec> loops) {
                List<JmlScanner.Comment> comments = before(tree);
                if (!comments.isEmpty()) {
                    if (loops == null) {
                        problem(unit, unit.source.start(tree), "A loop outside a method cannot have a contract");
                    } else {
                        attempt(() -> loops.put(tree, parser(unit, comments).loop()));
                    }
                }
            }

            @Override
            public Void visitWhileLoop(WhileLoopTree tree, Map<Tree, Jml.LoopSpec> loops) {
                loop(tree, loops);
                return super.visitWhileLoop(tree, loops);
            }

            @Override
            public Void visitForLoop(ForLoopTree tree, Map<Tree, Jml.LoopSpec> loops) {
                loop(tree, loops);
                return super.visitForLoop(tree, loops);
            }

            @Override
            public Void visitDoWhileLoop(DoWhileLoopTree tree, Map<Tree, Jml.LoopSpec> loops) {
                loop(tree, loops);
                return super.visitDoWhileLoop(tree, loops);
            }

            @Override
            public Void visitEnhancedForLoop(EnhancedForLoopTree tree, Map<Tree, Jml.LoopSpec> loops) {
                loop(tree, loops);
                return super.visitEnhancedForLoop(tree, loops);
            }

            private void attempt(Runnable action) {
                try {
                    action.run();
                } catch (ContractException e) {
                    problem(unit, e.position(), e.getMessage());
                }
            }
        }.scan(unit.tree, null);
        for (JmlScanner.Comment comment : unit.scanner.comments) {
            if (!used.contains(comment)) {
                problem(unit, comment.start(), "This JML comment stands before neither a method nor a loop");
            }
        }
    }

    private static JmlParser parser(Unit unit, List<JmlScanner.Comment> comments) {
        return new JmlParser(unit.scanner.jml, comments.getFirst().start(), comments.getLast().end());
    }

    // ---- Proving

    private void prove(AnttProject project, List<Checked> checked) throws IOException, InterruptedException {
        Map<String, List<Obligation>> modules = new LinkedHashMap<>();
        for (Checked c : checked) {
            modules.computeIfAbsent(typeName(c.contract), t -> new ArrayList<>()).addAll(c.obligations);
        }
        AnttProject.Outcome outcome = project.check(modules);
        if (outcome.succeeded()) {
            return;
        }
        for (Checked c : checked) {
            for (Obligation obligation : c.obligations) {
                String reason = outcome.failures().get(typeName(c.contract) + "#" + obligation.name());
                if (reason != null) {
                    problems.add(new Report.Problem(c.unit.file, line(c.unit, obligation.position()),
                        c.contract.display() + ": cannot prove '" + obligation.description() + "'. " + reason,
                        obligation.name(), obligation.statement()));
                }
            }
        }
        if (problems.isEmpty()) {
            problems.add(new Report.Problem(project.folder(), 0, "AnTT did not accept the proofs:\n" + outcome.output(), null, null));
        }
    }
}
