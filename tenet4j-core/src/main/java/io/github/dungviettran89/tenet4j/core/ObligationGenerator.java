// SPDX-License-Identifier: Apache-2.0
package io.github.dungviettran89.tenet4j.core;

import com.sun.source.tree.ArrayAccessTree;
import com.sun.source.tree.AssignmentTree;
import com.sun.source.tree.BinaryTree;
import com.sun.source.tree.BlockTree;
import com.sun.source.tree.BreakTree;
import com.sun.source.tree.CaseTree;
import com.sun.source.tree.CatchTree;
import com.sun.source.tree.ClassTree;
import com.sun.source.tree.CompoundAssignmentTree;
import com.sun.source.tree.ConditionalExpressionTree;
import com.sun.source.tree.ContinueTree;
import com.sun.source.tree.EmptyStatementTree;
import com.sun.source.tree.ExpressionStatementTree;
import com.sun.source.tree.ExpressionTree;
import com.sun.source.tree.ForLoopTree;
import com.sun.source.tree.IdentifierTree;
import com.sun.source.tree.IfTree;
import com.sun.source.tree.LiteralTree;
import com.sun.source.tree.MemberSelectTree;
import com.sun.source.tree.MethodInvocationTree;
import com.sun.source.tree.NewClassTree;
import com.sun.source.tree.ParenthesizedTree;
import com.sun.source.tree.ReturnTree;
import com.sun.source.tree.StatementTree;
import com.sun.source.tree.SwitchTree;
import com.sun.source.tree.ThrowTree;
import com.sun.source.tree.Tree;
import com.sun.source.tree.TryTree;
import com.sun.source.tree.TypeCastTree;
import com.sun.source.tree.UnaryTree;
import com.sun.source.tree.UnionTypeTree;
import com.sun.source.tree.VariableTree;
import com.sun.source.tree.WhileLoopTree;
import com.sun.source.util.TreePath;
import com.sun.source.util.TreeScanner;
import java.math.BigInteger;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.BiConsumer;
import java.util.function.BiFunction;
import java.util.function.Consumer;
import javax.lang.model.element.Element;
import javax.lang.model.element.ElementKind;
import javax.lang.model.element.ExecutableElement;
import javax.lang.model.element.Modifier;
import javax.lang.model.element.TypeElement;
import javax.lang.model.element.VariableElement;
import javax.lang.model.type.ArrayType;
import javax.lang.model.type.DeclaredType;
import javax.lang.model.type.TypeKind;
import javax.lang.model.type.TypeMirror;
import javax.lang.model.util.ElementFilter;

/**
 * Walks every path of one method and collects what must hold on it.
 *
 * <p>A path carries a {@link State}: the value of each variable, and the context, which is the list
 * of variables and hypotheses that an obligation on this path begins with. A loop is cut at its
 * head: the invariant must hold on entry and after each round, and what follows knows only the
 * invariant about the variables that the loop writes.
 */
final class ObligationGenerator {
    private static final int LIMIT = 2000;
    private static final String ZERO = Formula.number(BigInteger.ZERO);

    private record State(Map<Element, Value> variables, List<Obligation.Binder> context) {
        State with(Element variable, Value value) {
            Map<Element, Value> next = new LinkedHashMap<>(variables);
            next.put(variable, value);
            return new State(next, context);
        }
    }

    /** Where a statement can go besides its end. */
    private record Exits(Consumer<State> onBreak, Consumer<State> onContinue, BiConsumer<State, Value> onReturn,
            BiConsumer<State, TypeMirror> onThrow) { }

    private final JavaSource source;
    private final Contract contract;
    private final Contracts contracts;
    private final BiFunction<Contract, Jml.Logic, String> functions;
    private final List<Obligation> obligations = new ArrayList<>();
    private final Set<ExecutableElement> calls = new LinkedHashSet<>();
    private final Map<String, Integer> counters = new HashMap<>();
    private final Map<Tree, Integer> loopNumbers = new HashMap<>();
    private Map<Element, Value> initial;
    private Element self;

    /** What the generator may ask about the rest of the program. */
    interface Contracts {
        Contract of(ExecutableElement method);

        /** Whether a call from one method to the other can lead back to the first. */
        boolean isRecursive(ExecutableElement caller, ExecutableElement callee);

        /** The {@code static invariant} clauses of a class. They are assumed. */
        List<Jml.Clause> staticInvariants(TypeElement type);

        /** Notes that the proof assumes that nothing writes this static final array. */
        void assumeUnchanged(VariableElement array);
    }

    ObligationGenerator(Contract contract, Contracts contracts,
            BiFunction<Contract, Jml.Logic, String> functions) {
        this.source = contract.source();
        this.contract = contract;
        this.contracts = contracts;
        this.functions = functions;
    }

    /** The methods whose contracts this method uses. Known after {@link #generate}. */
    Set<ExecutableElement> calls() {
        return calls;
    }

    List<Obligation> generate() {
        ExecutableElement method = contract.element();
        TypeElement type = (TypeElement) method.getEnclosingElement();
        int start = source.start(contract.tree());
        self = type;
        State state = statics(new State(new LinkedHashMap<>(), List.of()), type);
        if (isConstructor(method)) {
            requireNoInitializers(start);
            state = state.with(type, new Value.Obj(type.asType(), Map.of()));
        } else if (!method.getModifiers().contains(Modifier.STATIC)) {
            state = havoc(state, type, type.asType(), "this");
        }
        for (VariableElement parameter : method.getParameters()) {
            state = havoc(state, parameter, parameter.asType(), parameter.getSimpleName().toString());
        }
        initial = state.variables();
        // The fields of a new object have no value yet.
        Map<Element, Value> before = isConstructor(method) ? without(initial, type) : initial;
        SpecTranslator atStart = translator(contract, before, before, null);
        for (Jml.SpecCase spec : contract.cases()) {
            State inCase = state;
            for (Jml.Clause clause : spec.requires()) {
                oblige("defined", clause.position(), "requires divides by zero", inCase, atStart.defined(clause.condition()));
                inCase = assume(inCase, atStart.formula(clause.condition()));
            }
        }
        state = assume(state, precondition(contract, atStart));
        Exits exits = new Exits(null, null, this::checkReturn, this::checkThrow);
        execute(contract.tree().getBody().getStatements(), 0, state, exits, end -> checkReturn(end, null));
        return obligations;
    }

    /** The compiler puts initializers into each constructor. Tenet4J does not translate them. */
    private void requireNoInitializers(int position) {
        for (Tree member : ((ClassTree) contract.path().getParentPath().getLeaf()).getMembers()) {
            boolean runs = member instanceof BlockTree block && !block.isStatic()
                || member instanceof VariableTree field && field.getInitializer() != null
                    && source.element(path(field)) instanceof VariableElement variable && !source.isStatic(variable)
                    && variable.getConstantValue() == null;
            if (runs) {
                throw new ContractException(position,
                    "Tenet4J does not support field initializers that are no constants, and initializer blocks");
            }
        }
    }

    private static boolean isConstructor(ExecutableElement method) {
        return method.getKind() == ElementKind.CONSTRUCTOR;
    }

    private static Map<Element, Value> without(Map<Element, Value> variables, Element key) {
        Map<Element, Value> result = new LinkedHashMap<>(variables);
        result.remove(key);
        return result;
    }

    /** Gives the static final arrays and objects that the method mentions a value, and assumes what the class says of them. */
    private State statics(State state, TypeElement type) {
        List<VariableElement> fields = ElementFilter.fieldsIn(type.getEnclosedElements()).stream()
            .filter(f -> f.getModifiers().containsAll(Set.of(Modifier.STATIC, Modifier.FINAL)) && f.getConstantValue() == null)
            .toList();
        Set<String> mentioned = new LinkedHashSet<>(source.namesIn(contract));
        List<Jml.Clause> invariants = new ArrayList<>();
        for (Jml.Clause invariant : contracts.staticInvariants(type)) {
            Set<String> names = source.namesIn(invariant);
            if (fields.stream().map(f -> f.getSimpleName().toString()).anyMatch(n -> names.contains(n) && mentioned.contains(n))) {
                invariants.add(invariant);
                mentioned.addAll(names);
            }
        }
        for (VariableElement field : fields) {
            if (!mentioned.contains(field.getSimpleName().toString())) {
                continue;
            }
            if (field.asType() instanceof ArrayType array) {
                Bound table = table(state, field.getSimpleName().toString(), array);
                state = table.state().with(field, table.value());
                if (table.value() instanceof Value.Table) {
                    contracts.assumeUnchanged(field);
                }
            } else {
                state = havoc(state, field, field.asType(), field.getSimpleName().toString());
            }
        }
        SpecTranslator translator = translator(contract, state.variables(), state.variables(), null);
        for (Jml.Clause invariant : invariants) {
            state = assume(state, translator.formula(invariant.condition()));
        }
        return state;
    }

    // ---- Contracts

    private static Formula requires(Jml.SpecCase spec, SpecTranslator translator) {
        return Formula.and(spec.requires().stream().map(c -> translator.formula(c.condition())).toList());
    }

    private static Formula precondition(Contract contract, SpecTranslator translator) {
        return contract.cases().stream().map(c -> requires(c, translator)).reduce(Formula.FALSE, Formula::or);
    }

    private SpecTranslator translator(Contract of, Map<Element, Value> now, Map<Element, Value> old, Value result) {
        return new SpecTranslator(scope(of, now), scope(of, old), result,
            name -> of.source().constant(of.element(), name), call -> functions.apply(of, call), this::fresh);
    }

    private static SpecTranslator.Scope scope(Contract of, Map<Element, Value> variables) {
        // The parameters have the names of the text that holds the contract. A class file may have other names or none.
        Map<String, Element> parameters = new HashMap<>();
        for (int i = 0; i < of.element().getParameters().size(); i++) {
            parameters.put(of.tree().getParameters().get(i).getName().toString(), of.element().getParameters().get(i));
        }
        return name -> parameters.containsKey(name) ? variables.get(parameters.get(name)) : variables.entrySet().stream()
            .filter(e -> !parameters.containsValue(e.getKey()))
            .filter(e -> e.getKey() instanceof TypeElement ? name.equals("this") : e.getKey().getSimpleName().contentEquals(name))
            .map(Map.Entry::getValue).findFirst().orElse(null);
    }

    private void checkReturn(State state, Value result) {
        Map<Element, Value> after = initial;
        if (isConstructor(contract.element())) {
            after = new LinkedHashMap<>(initial);
            after.put(self, state.variables().get(self));
        }
        SpecTranslator before = translator(contract, without(initial, isConstructor(contract.element()) ? self : null), initial, null);
        SpecTranslator translator = translator(contract, after, initial, result);
        for (Jml.SpecCase spec : contract.cases()) {
            State inCase = assume(state, requires(spec, before));
            if (spec.behavior() == Jml.Behavior.EXCEPTIONAL) {
                oblige("post", spec.position(), "the method must throw, and not return", inCase, Formula.FALSE);
            }
            for (Jml.Clause clause : spec.ensures()) {
                oblige("defined", clause.position(), "ensures divides by zero", inCase, translator.defined(clause.condition()));
                oblige("post", clause.position(), "ensures", inCase, translator.formula(clause.condition()));
            }
        }
    }

    private List<TypeMirror> allowed(Contract of, Jml.SpecCase spec) {
        if (spec.behavior() == Jml.Behavior.NORMAL) {
            return List.of();
        }
        if (spec.signalsOnly().isPresent()) {
            return spec.signalsOnly().get().stream()
                .map(name -> of.source().exception(of.element(), name, spec.position())).toList();
        }
        List<TypeMirror> types = new ArrayList<>(of.element().getThrownTypes());
        spec.signals().forEach(s -> types.add(of.source().exception(of.element(), s.exception(), s.position())));
        return types;
    }

    private void checkThrow(State state, TypeMirror thrown) {
        SpecTranslator translator = translator(contract, initial, initial, null);
        for (Jml.SpecCase spec : contract.cases()) {
            State inCase = assume(state, requires(spec, translator));
            if (allowed(contract, spec).stream().noneMatch(type -> source.isSubtype(thrown, type))) {
                oblige("throw", spec.position(), "the contract does not allow " + thrown, inCase, Formula.FALSE);
            }
            for (Jml.Signals signals : spec.signals()) {
                TypeMirror type = source.exception(contract.element(), signals.exception(), signals.position());
                // What is thrown can be of a subtype of `thrown`.
                if (source.isSubtype(thrown, type) || source.isSubtype(type, thrown)) {
                    oblige("defined", signals.position(), "signals divides by zero", inCase, translator.defined(signals.condition()));
                    oblige("throw", signals.position(), "signals " + thrown, inCase,
                        translator.formula(signals.condition()));
                }
            }
        }
    }

    // ---- Context and obligations

    private String fresh(String name) {
        String base = name.replace('$', '_');
        return base + "_" + (counters.merge("variable " + base, 1, Integer::sum) - 1);
    }

    private State bind(State state, String name, String type) {
        List<Obligation.Binder> context = new ArrayList<>(state.context());
        context.add(new Obligation.Binder(name, type));
        return new State(state.variables(), context);
    }

    private State assume(State state, Formula formula) {
        if (formula instanceof Formula.And and) {
            for (Formula part : and.parts()) {
                state = assume(state, part);
            }
            return state;
        }
        return formula.equals(Formula.TRUE) ? state : bind(state, "h" + (state.context().size() + 1), formula.text());
    }

    private static boolean isImpossible(State state) {
        return !state.context().isEmpty() && state.context().getLast().type().equals(Formula.FALSE.text());
    }

    private record Bound(State state, Value value) { }

    /** A new value of which only the type is known. */
    private Bound unknown(State state, String name, TypeMirror type) {
        String symbol = fresh(name);
        TypeMirror primitive = source.unboxed(type);
        switch (primitive.getKind()) {
            case BOOLEAN:
                return new Bound(bind(state, symbol, "Bool"), new Value.Truth(new Formula.Flag(symbol, true)));
            case INT, LONG:
                return new Bound(assume(bind(state, symbol, "ℤ"),
                    new Formula.Range(primitive.getKind() == TypeKind.LONG ? "IsLong" : "IsInt", symbol)), new Value.Num(symbol));
            case DOUBLE:
                return new Bound(assume(bind(state, symbol, "Float"), new Formula.Range("Double.IsDouble", symbol)),
                    new Value.Real(symbol));
            case DECLARED:
                TypeElement element = (TypeElement) ((DeclaredType) type).asElement();
                if (element.getKind() == ElementKind.ENUM) {
                    return new Bound(assume(bind(state, symbol, "ℤ"), Formula.and(Formula.compare("<=", ZERO, symbol),
                        Formula.compare("<", symbol, Formula.number(BigInteger.valueOf(source.enumConstants(element).size()))))),
                        new Value.Num(symbol));
                }
                Value.Obj object = new Value.Obj(type, Map.of());
                for (TypeElement declaring = element; declaring != null; declaring = source.superclass(declaring)) {
                    for (VariableElement field : ElementFilter.fieldsIn(declaring.getEnclosedElements())) {
                        if (!field.getModifiers().contains(Modifier.FINAL) || field.getModifiers().contains(Modifier.STATIC)) {
                            continue;
                        }
                        if (isScalar(field.asType())) {
                            Bound inner = unknown(state, name + "_" + field.getSimpleName(), field.asType());
                            state = inner.state();
                            object = object.with(field, inner.value());
                        } else if (field.asType().getKind() == TypeKind.DECLARED) {
                            // An object in an object: nothing is known of its own fields.
                            object = object.with(field, new Value.Obj(field.asType(), Map.of()));
                        }
                    }
                }
                return new Bound(state, object);
            default:
                return new Bound(state, new Value.Opaque());
        }
    }

    /** A static final array: an unknown function that stays the same. The build reports this assumption. */
    private Bound table(State state, String name, ArrayType type) {
        TypeKind component = type.getComponentType().getKind();
        if (component != TypeKind.INT && component != TypeKind.LONG) {
            return new Bound(state, new Value.Opaque());
        }
        String symbol = fresh(name);
        String length = fresh(name + "_length");
        State bound = assume(bind(bind(state, symbol, "ℤ → ℤ"), length, "ℤ"), Formula.and(
            new Formula.Range("IsInt", length), Formula.compare("<=", ZERO, length)));
        return new Bound(bound, new Value.Table(symbol, length, component == TypeKind.LONG));
    }

    private boolean isScalar(TypeMirror type) {
        return switch (type.getKind()) {
            case BOOLEAN, INT, LONG, DOUBLE -> true;
            case DECLARED -> ((DeclaredType) type).asElement().getKind() == ElementKind.ENUM;
            default -> false;
        };
    }

    private State havoc(State state, Element variable, TypeMirror type, String name) {
        Bound bound = unknown(state, name, type);
        return bound.state().with(variable, bound.value());
    }

    private void oblige(String kind, int position, String description, State state, Formula goal) {
        switch (goal) {
            case Formula.And and -> and.parts().forEach(part -> oblige(kind, position, description, state, part));
            case Formula.Implies implies ->
                oblige(kind, position, description, assume(state, implies.premise()), implies.conclusion());
            case Formula.Quantified q when q.universal() ->
                oblige(kind, position, description, assume(bind(state, q.name(), "ℤ"), q.range()), q.body());
            default -> {
                if (goal.equals(Formula.TRUE)) {
                    return;
                }
                if (obligations.size() == LIMIT) {
                    throw new ContractException(source.start(contract.tree()),
                        "The method has more than " + LIMIT + " obligations. Split it into smaller methods.");
                }
                obligations.add(new Obligation(contract.id() + "_" + kind + "_" + counters.merge(kind, 1, Integer::sum),
                    position, description, state.context(), goal.text()));
            }
        }
    }

    // ---- Types

    private Unsupported unsupported(Tree tree, String what) {
        return new Unsupported(source.start(tree), what);
    }

    private TypeMirror type(Tree tree) {
        return source.unboxed(source.type(path(tree)));
    }

    /** Whether an integer operation is done in long. */
    private boolean isLong(Tree tree) {
        return isLong(type(tree), tree);
    }

    private boolean isLong(TypeMirror type, Tree tree) {
        return switch (type.getKind()) {
            case INT -> false;
            case LONG -> true;
            default -> throw unsupported(tree, "arithmetic on the type " + type);
        };
    }

    private String number(Value value, Tree tree) {
        if (value instanceof Value.Num number) {
            return number.term();
        }
        throw unsupported(tree, "this value as an integer");
    }

    private String real(Value value, Tree tree) {
        return switch (value) {
            case Value.Real real -> real.term();
            case Value.Num number -> Reals.of(number).term();
            default -> throw unsupported(tree, "this value as a double");
        };
    }

    private Formula truth(Value value, Tree tree) {
        if (value instanceof Value.Truth truth) {
            return truth.formula();
        }
        throw unsupported(tree, "this value as a boolean");
    }

    /** The conversion of an assignment, an argument or a result (JLS 5.2, 5.3). */
    private static Value convert(Value value, TypeMirror target) {
        return target.getKind() == TypeKind.DOUBLE && value instanceof Value.Num number ? Reals.of(number)
            : value instanceof Value.Obj object ? object.as(target) : value;
    }

    private TreePath path(Tree tree) {
        return TreePath.getPath(contract.path().getCompilationUnit(), tree);
    }

    private static String suffix(boolean isLong) {
        return isLong ? "long" : "int";
    }

    private static String wrap(boolean isLong, String term) {
        return "(wrap_" + suffix(isLong) + " " + term + ")";
    }

    // ---- Statements

    private void execute(List<? extends StatementTree> statements, int index, State state, Exits exits,
            Consumer<State> next) {
        if (index == statements.size()) {
            next.accept(state);
        } else {
            execute(statements.get(index), state, exits, after -> execute(statements, index + 1, after, exits, next));
        }
    }

    /**
     * What Tenet4J cannot translate must be unreachable. The statements that follow run inside this call, but each
     * of them catches its own exception, so what arrives here is about this statement.
     */
    private void execute(StatementTree statement, State state, Exits exits, Consumer<State> next) {
        try {
            translate(statement, state, exits, next);
        } catch (Unsupported e) {
            oblige("unreachable", e.position(), "Tenet4J does not support " + e.getMessage()
                + ", so this code must be unreachable", state, Formula.FALSE);
        }
    }

    private void translate(StatementTree statement, State state, Exits exits, Consumer<State> next) {
        switch (statement) {
            case BlockTree block -> execute(block.getStatements(), 0, state, exits, next);
            case EmptyStatementTree empty -> next.accept(state);
            case ExpressionStatementTree e when isSuperOfObject(e) -> next.accept(state);
            case ExpressionStatementTree e -> evaluate(e.getExpression(), state, exits, (after, value) -> next.accept(after));
            case VariableTree variable -> {
                Element element = source.element(path(variable));
                if (variable.getInitializer() == null) {
                    next.accept(state);
                } else {
                    evaluate(variable.getInitializer(), state, exits, (after, value) ->
                        next.accept(after.with(element, convert(value, element.asType()))));
                }
            }
            case IfTree branch -> branch(branch.getCondition(), state, exits,
                then -> execute(branch.getThenStatement(), then, exits, next),
                otherwise -> {
                    if (branch.getElseStatement() == null) {
                        next.accept(otherwise);
                    } else {
                        execute(branch.getElseStatement(), otherwise, exits, next);
                    }
                });
            case ReturnTree result -> {
                if (result.getExpression() == null) {
                    exits.onReturn().accept(state, null);
                } else {
                    evaluate(result.getExpression(), state, exits, (after, value) ->
                        exits.onReturn().accept(after, convert(value, contract.element().getReturnType())));
                }
            }
            case ThrowTree thrown -> {
                ExpressionTree expression = strip(thrown.getExpression());
                if (!(expression instanceof NewClassTree created) || created.getClassBody() != null
                        || created.getEnclosingExpression() != null) {
                    throw unsupported(thrown, "a throw statement other than 'throw new'");
                }
                created.getArguments().forEach(this::requireEffectFree);
                exits.onThrow().accept(state, source.type(path(created)));
            }
            case BreakTree b when b.getLabel() == null && exits.onBreak() != null -> exits.onBreak().accept(state);
            case ContinueTree c when c.getLabel() == null && exits.onContinue() != null -> exits.onContinue().accept(state);
            case WhileLoopTree loop -> loop(loop, loop.getCondition(), loop.getStatement(), List.of(), state, exits, next);
            case ForLoopTree loop -> execute(loop.getInitializer(), 0, state, exits, ready ->
                loop(loop, loop.getCondition(), loop.getStatement(), loop.getUpdate(), ready, exits, next));
            case SwitchTree choice -> evaluate(choice.getExpression(), state, exits, (after, value) ->
                choose(choice, number(value, choice.getExpression()), after, exits, next));
            case TryTree attempt when attempt.getResources().isEmpty() && attempt.getFinallyBlock() == null ->
                execute(attempt.getBlock(), state, new Exits(exits.onBreak(), exits.onContinue(), exits.onReturn(),
                    (failed, thrown) -> handle(attempt.getCatches(), 0, failed, thrown, exits, next)), next);
            default -> throw unsupported(statement, "this statement (" + statement.getKind() + ")");
        }
    }

    /** The call of `super()` that the compiler adds to the constructor of a class that extends Object. */
    private boolean isSuperOfObject(ExpressionStatementTree statement) {
        return statement.getExpression() instanceof MethodInvocationTree call
            && call.getMethodSelect().toString().equals("super")
            && method(call).getEnclosingElement().toString().equals("java.lang.Object");
    }

    private void choose(SwitchTree choice, String value, State state, Exits exits, Consumer<State> next) {
        Exits inside = new Exits(next, exits.onContinue(), exits.onReturn(), exits.onThrow());
        List<? extends CaseTree> cases = choice.getCases();
        Formula other = Formula.TRUE;
        int defaultCase = -1;
        for (int i = 0; i < cases.size(); i++) {
            Formula matches = Formula.FALSE;
            for (ExpressionTree label : cases.get(i).getExpressions()) {
                Value constant = pure(label, state);
                matches = Formula.or(matches, Formula.compare("==", value, number(constant, label)));
            }
            if (cases.get(i).getGuard() != null
                    || cases.get(i).getLabels().size() > cases.get(i).getExpressions().size() && !isDefault(cases.get(i))) {
                throw unsupported(cases.get(i), "a pattern in a switch");
            }
            if (isDefault(cases.get(i))) {
                defaultCase = i;
            }
            if (!matches.equals(Formula.FALSE)) {
                int start = i;
                follow(assume(state, matches), s -> run(cases, start, s, inside, next));
                other = Formula.and(other, Formula.not(matches));
            }
        }
        int otherwise = defaultCase;
        follow(assume(state, other), otherwise < 0 ? next : s -> run(cases, otherwise, s, inside, next));
    }

    private static boolean isDefault(CaseTree tree) {
        return tree.getLabels().stream().anyMatch(l -> l.getKind() == Tree.Kind.DEFAULT_CASE_LABEL);
    }

    private void run(List<? extends CaseTree> cases, int index, State state, Exits exits, Consumer<State> next) {
        if (index == cases.size()) {
            next.accept(state);
        } else if (cases.get(index).getCaseKind() == CaseTree.CaseKind.RULE) {
            if (!(cases.get(index).getBody() instanceof StatementTree body)) {
                throw unsupported(cases.get(index), "this case");
            }
            execute(body, state, exits, next);
        } else {
            execute(cases.get(index).getStatements(), 0, state, exits, s -> run(cases, index + 1, s, exits, next));
        }
    }

    private void handle(List<? extends CatchTree> clauses, int index, State state, TypeMirror thrown, Exits exits,
            Consumer<State> next) {
        if (index == clauses.size()) {
            exits.onThrow().accept(state, thrown);
            return;
        }
        CatchTree clause = clauses.get(index);
        Tree declared = clause.getParameter().getType();
        List<? extends Tree> types = declared instanceof UnionTypeTree union ? union.getTypeAlternatives() : List.of(declared);
        boolean catches = false;
        boolean mayCatch = false;
        for (Tree tree : types) {
            TypeMirror type = source.type(path(tree));
            catches |= source.isSubtype(thrown, type);
            mayCatch |= source.isSubtype(type, thrown);
        }
        if (catches || mayCatch) {
            execute(clause.getBlock(), state.with(source.element(path(clause.getParameter())), new Value.Opaque()), exits, next);
        }
        if (!catches) {
            handle(clauses, index + 1, state, thrown, exits, next);
        }
    }

    private void loop(StatementTree loop, ExpressionTree condition, StatementTree body,
            List<? extends StatementTree> update, State state, Exits exits, Consumer<State> next) {
        Jml.LoopSpec spec = contract.loops().get(loop);
        if (spec == null) {
            throw new ContractException(source.start(loop), "The loop needs a loop_invariant and a decreases clause");
        }
        String kind = "loop" + loopNumbers.computeIfAbsent(loop, l -> loopNumbers.size() + 1);
        // The contract can name only what is in scope at the loop. Another variable of the same name may have a
        // value too: one from a block that has ended, or one from the body.
        Set<Element> visible = new LinkedHashSet<>(state.variables().keySet());
        visible.removeIf(variable -> !isVisible(variable, loop));
        SpecTranslator atEntry = translator(contract, restrict(state, visible), initial, null);
        spec.invariants().forEach(c -> oblige("defined", c.position(), "loop_invariant divides by zero", state,
            atEntry.defined(c.condition())));
        spec.invariants().forEach(c -> oblige(kind + "_entry", c.position(), "loop_invariant on entry", state,
            atEntry.formula(c.condition())));

        State head = state;
        for (Element variable : writtenBy(loop)) {
            if (state.variables().containsKey(variable)) {
                head = havoc(head, variable, variable.asType(), variable.getSimpleName().toString());
            } else if (isDeclaredBefore(variable, loop)) {
                throw unsupported(loop, "a loop that writes '" + variable + "', which has no value before it,");
            }
        }
        SpecTranslator atHead = translator(contract, restrict(head, visible), initial, null);
        for (Jml.Clause clause : spec.invariants()) {
            head = assume(head, atHead.formula(clause.condition()));
        }
        String measure = atHead.number(spec.decreases().condition());

        Consumer<State> endOfRound = s -> {
            SpecTranslator translator = translator(contract, restrict(s, visible), initial, null);
            spec.invariants().forEach(c -> oblige("defined", c.position(), "loop_invariant divides by zero", s,
                translator.defined(c.condition())));
            spec.invariants().forEach(c -> oblige(kind + "_step", c.position(), "loop_invariant after a round", s,
                translator.formula(c.condition())));
            oblige(kind + "_decreases", spec.decreases().position(), "decreases", s, Formula.and(
                Formula.compare("<=", ZERO, measure),
                Formula.compare("<", translator.number(spec.decreases().condition()), measure)));
        };
        Consumer<State> afterBody = s -> execute(update, 0, s, exits, endOfRound);
        Exits inLoop = new Exits(next, afterBody, exits.onReturn(), exits.onThrow());
        Consumer<State> round = s -> execute(body, s, inLoop, afterBody);
        if (condition == null) {
            round.accept(head);
        } else {
            branch(condition, head, exits, round, next);
        }
    }

    private static Map<Element, Value> restrict(State state, Set<Element> visible) {
        Map<Element, Value> result = new LinkedHashMap<>(state.variables());
        result.keySet().retainAll(visible);
        return result;
    }

    private boolean isVisible(Element variable, StatementTree loop) {
        Tree declaration = source.tree(variable);
        if (declaration == null) {
            return false;
        }
        Tree scope = path(declaration).getParentPath().getLeaf();
        for (Tree around : path(loop)) {
            if (around == scope) {
                return true;
            }
        }
        return false;
    }

    private boolean isDeclaredBefore(Element variable, StatementTree loop) {
        Tree declaration = source.tree(variable);
        return declaration == null || source.start(declaration) < source.start(loop);
    }

    private Set<Element> writtenBy(StatementTree loop) {
        Set<Element> written = new LinkedHashSet<>();
        new TreeScanner<Void, Void>() {
            private void add(ExpressionTree target) {
                Element element = source.element(path(strip(target)));
                if (element != null) {
                    written.add(element);
                }
            }

            @Override
            public Void visitAssignment(AssignmentTree tree, Void unused) {
                add(tree.getVariable());
                return super.visitAssignment(tree, unused);
            }

            @Override
            public Void visitCompoundAssignment(CompoundAssignmentTree tree, Void unused) {
                add(tree.getVariable());
                return super.visitCompoundAssignment(tree, unused);
            }

            @Override
            public Void visitUnary(UnaryTree tree, Void unused) {
                switch (tree.getKind()) {
                    case PREFIX_INCREMENT, PREFIX_DECREMENT, POSTFIX_INCREMENT, POSTFIX_DECREMENT -> add(tree.getExpression());
                    default -> { }
                }
                return super.visitUnary(tree, unused);
            }
        }.scan(loop, null);
        return written;
    }

    // ---- Expressions

    private static ExpressionTree strip(ExpressionTree tree) {
        while (tree instanceof ParenthesizedTree parentheses) {
            tree = parentheses.getExpression();
        }
        return tree;
    }

    /** Accepts what an exception message is made of: it is not translated, so it must not do anything. */
    private void requireEffectFree(ExpressionTree tree) {
        switch (strip(tree)) {
            case LiteralTree literal -> { }
            case IdentifierTree name -> { }
            case MemberSelectTree select when source.element(path(select)) instanceof VariableElement v
                && v.getConstantValue() != null -> { }
            case UnaryTree u when u.getKind() == Tree.Kind.UNARY_MINUS -> requireEffectFree(u.getExpression());
            case BinaryTree b when b.getKind() == Tree.Kind.PLUS -> {
                requireEffectFree(b.getLeftOperand());
                requireEffectFree(b.getRightOperand());
            }
            default -> throw unsupported(tree, "this argument of an exception");
        }
    }

    /** Whether the value can be written as one term: no exception, no assignment and no call of a method with a contract. */
    private boolean isPure(ExpressionTree expression) {
        return switch (strip(expression)) {
            case LiteralTree literal -> true;
            case IdentifierTree name -> true;
            case MemberSelectTree select -> isStaticName(select) || isPure(select.getExpression());
            case TypeCastTree cast -> isPure(cast.getExpression());
            case UnaryTree u -> switch (u.getKind()) {
                case UNARY_MINUS, UNARY_PLUS, BITWISE_COMPLEMENT, LOGICAL_COMPLEMENT -> isPure(u.getExpression());
                default -> false;
            };
            case BinaryTree b -> isPure(b.getLeftOperand()) && isPure(b.getRightOperand())
                && (b.getKind() != Tree.Kind.DIVIDE && b.getKind() != Tree.Kind.REMAINDER
                    || type(b).getKind() == TypeKind.DOUBLE || isNonZeroLiteral(b.getRightOperand()));
            case ConditionalExpressionTree c ->
                isPure(c.getCondition()) && isPure(c.getTrueExpression()) && isPure(c.getFalseExpression());
            case MethodInvocationTree call -> {
                Jdk.Method known = Jdk.find(method(call));
                yield known != null && known.exceptionUnless() == null
                    && !(call.getMethodSelect() instanceof MemberSelectTree select && !isStaticName(select))
                    && call.getArguments().stream().allMatch(this::isPure);
            }
            default -> false;
        };
    }

    /** Whether this is `Type.name`. In `f().name` the call of f is evaluated too, also if the member is static. */
    private boolean isStaticName(MemberSelectTree select) {
        return source.isStatic(source.element(path(select)))
            && source.element(path(select.getExpression())) instanceof TypeElement;
    }

    private static boolean isNonZeroLiteral(ExpressionTree tree) {
        return strip(tree) instanceof LiteralTree literal && literal.getValue() instanceof Number n && n.longValue() != 0;
    }

    private void branch(ExpressionTree condition, State state, Exits exits, Consumer<State> whenTrue,
            Consumer<State> whenFalse) {
        ExpressionTree stripped = strip(condition);
        if (!isPure(stripped)) {
            if (stripped instanceof UnaryTree u && u.getKind() == Tree.Kind.LOGICAL_COMPLEMENT) {
                branch(u.getExpression(), state, exits, whenFalse, whenTrue);
                return;
            }
            if (stripped instanceof BinaryTree b && b.getKind() == Tree.Kind.CONDITIONAL_AND) {
                branch(b.getLeftOperand(), state, exits,
                    s -> branch(b.getRightOperand(), s, exits, whenTrue, whenFalse), whenFalse);
                return;
            }
            if (stripped instanceof BinaryTree b && b.getKind() == Tree.Kind.CONDITIONAL_OR) {
                branch(b.getLeftOperand(), state, exits, whenTrue,
                    s -> branch(b.getRightOperand(), s, exits, whenTrue, whenFalse));
                return;
            }
        }
        evaluate(stripped, state, exits, (after, value) -> {
            Formula formula = truth(value, stripped);
            follow(assume(after, formula), whenTrue);
            follow(assume(after, Formula.not(formula)), whenFalse);
        });
    }

    private static void follow(State state, Consumer<State> path) {
        if (!isImpossible(state)) {
            path.accept(state);
        }
    }

    private void evaluate(ExpressionTree expression, State state, Exits exits, BiConsumer<State, Value> next) {
        switch (expression) {
            case ParenthesizedTree p -> evaluate(p.getExpression(), state, exits, next);
            case LiteralTree literal -> next.accept(state, switch (literal.getValue()) {
                case Boolean b -> new Value.Truth(b ? Formula.TRUE : Formula.FALSE);
                case Integer i -> new Value.Num(Formula.number(BigInteger.valueOf(i)));
                case Long l -> new Value.Num(Formula.number(BigInteger.valueOf(l)));
                case Double d -> new Value.Real(Reals.literal(d));
                case String s -> new Value.Opaque();
                case null, default -> throw unsupported(literal, "this literal");
            });
            case IdentifierTree name -> next.accept(state, read(name, state));
            case MemberSelectTree select when isStaticName(select) ->
                next.accept(state, read(select, state));
            case MemberSelectTree select -> evaluate(select.getExpression(), state, exits, (after, object) ->
                next.accept(after, field(object, source.element(path(select)), select)));
            case ArrayAccessTree access -> evaluate(access.getExpression(), state, exits, (s, array) ->
                evaluate(access.getIndex(), s, exits, (after, index) -> element(access, array, index, after, exits, next)));
            case NewClassTree created when created.getClassBody() == null && created.getEnclosingExpression() == null -> {
                ExecutableElement constructor = (ExecutableElement) source.element(path(created));
                arguments(constructor, created.getArguments(), 0, new ArrayList<>(), state, exits, (after, values) ->
                    call(created, constructor, null, values, after, exits, next));
            }
            case TypeCastTree cast -> evaluate(cast.getExpression(), state, exits, (after, value) -> {
                TypeKind from = type(cast.getExpression()).getKind();
                TypeKind to = type(cast).getKind();
                if (from == TypeKind.DECLARED || to == TypeKind.DECLARED) {
                    if (!source.isSubtype(type(cast.getExpression()), type(cast))) {
                        throw unsupported(cast, "a cast that can fail");
                    }
                    next.accept(after, convert(value, type(cast)));
                } else if (from == to) {
                    next.accept(after, value);
                } else if (to == TypeKind.DOUBLE) {
                    next.accept(after, new Value.Real(real(value, cast)));
                } else if (from == TypeKind.INT && to == TypeKind.LONG) {
                    next.accept(after, value);
                } else if (from == TypeKind.LONG && to == TypeKind.INT) {
                    next.accept(after, new Value.Num(wrap(false, number(value, cast))));
                } else {
                    throw unsupported(cast, "this cast");
                }
            });
            case UnaryTree unary -> unary(unary, state, exits, next);
            case BinaryTree binary -> binary(binary, state, exits, next);
            case ConditionalExpressionTree conditional -> conditional(conditional, state, exits, next);
            case AssignmentTree assignment -> evaluate(assignment.getExpression(), state, exits, (after, value) -> {
                Value converted = convert(value, source.type(path(assignment.getVariable())));
                next.accept(assign(assignment.getVariable(), converted, after), converted);
            });
            case CompoundAssignmentTree assignment -> compoundAssignment(assignment, state, exits, next);
            case MethodInvocationTree call -> {
                ExecutableElement method = method(call);
                receiver(call, method, state, exits, (ready, object) ->
                    arguments(method, call.getArguments(), 0, new ArrayList<>(), ready, exits, (after, values) ->
                        call(call, method, object, values, after, exits, next)));
            }
            default -> throw unsupported(expression, "this expression (" + expression.getKind() + ")");
        }
    }

    private Value field(Value object, Element field, Tree tree) {
        Value value = object instanceof Value.Obj o && field instanceof VariableElement variable ? o.fields().get(variable)
            : object instanceof Value.Table t && field.getSimpleName().contentEquals("length") ? new Value.Num(t.length()) : null;
        if (value == null) {
            throw unsupported(tree, "reading the field '" + field + "'");
        }
        return value;
    }

    private void element(ArrayAccessTree tree, Value array, Value index, State state, Exits exits,
            BiConsumer<State, Value> next) {
        if (!(array instanceof Value.Table table)) {
            throw unsupported(tree, "this array");
        }
        String i = number(index, tree.getIndex());
        Formula inside = Formula.and(Formula.compare("<=", ZERO, i), Formula.compare("<", i, table.length()));
        exits.onThrow().accept(assume(state, Formula.not(inside)), source.exception("java.lang.ArrayIndexOutOfBoundsException"));
        String value = "(" + table.function() + " " + i + ")";
        next.accept(assume(assume(state, inside), new Formula.Range(table.isLong() ? "IsLong" : "IsInt", value)), new Value.Num(value));
    }

    /** Writes a local variable or, in a constructor, a field of the new object. */
    private State assign(ExpressionTree target, Value value, State state) {
        ExpressionTree tree = strip(target);
        Element element = source.element(path(tree));
        boolean isOwnField = element != null && element.getKind() == ElementKind.FIELD && !source.isStatic(element)
            && element.getEnclosingElement().equals(self) && isConstructor(contract.element())
            && (tree instanceof IdentifierTree || tree instanceof MemberSelectTree s && s.getExpression().toString().equals("this"));
        if (isOwnField) {
            if (!element.getModifiers().contains(Modifier.FINAL)) {
                throw unsupported(tree, "writing '" + tree + "', which is not final");
            }
            return state.with(self, ((Value.Obj) state.variables().get(self)).with((VariableElement) element, value));
        }
        return state.with(local(tree, state, false), value);
    }

    private Value read(ExpressionTree tree, State state) {
        Element element = source.element(path(tree));
        if (tree instanceof IdentifierTree name && name.getName().contentEquals("this")) {
            return state.variables().get(self);
        }
        if (element.getKind() == ElementKind.ENUM_CONSTANT) {
            return new Value.Num(Formula.number(BigInteger.valueOf(
                source.enumConstants((TypeElement) element.getEnclosingElement()).indexOf(element))));
        }
        Value value = state.variables().get(element);
        if (value != null) {
            return value;
        }
        if (element.getKind() == ElementKind.FIELD && !source.isStatic(element) && element.getEnclosingElement().equals(self)
                && state.variables().get(self) instanceof Value.Obj object) {
            return field(object, element, tree);
        }
        if (element instanceof VariableElement variable && variable.getConstantValue() != null) {
            switch (variable.getConstantValue()) {
                case Integer i -> {
                    return new Value.Num(Formula.number(BigInteger.valueOf(i)));
                }
                case Long l -> {
                    return new Value.Num(Formula.number(BigInteger.valueOf(l)));
                }
                case Boolean b -> {
                    return new Value.Truth(b ? Formula.TRUE : Formula.FALSE);
                }
                case Double d -> {
                    return new Value.Real(Reals.literal(d));
                }
                case String s -> {
                    return new Value.Opaque();
                }
                default -> { }
            }
        }
        throw unsupported(tree, "reading '" + tree + "'");
    }

    private Element local(ExpressionTree tree, State state, boolean isRead) {
        Element element = source.element(path(strip(tree)));
        if (element == null || element.getKind() != ElementKind.LOCAL_VARIABLE && element.getKind() != ElementKind.PARAMETER
                || isRead && !state.variables().containsKey(element)) {
            throw unsupported(tree, "writing '" + tree + "', which is not a local variable");
        }
        return element;
    }

    private void unary(UnaryTree tree, State state, Exits exits, BiConsumer<State, Value> next) {
        switch (tree.getKind()) {
            case UNARY_PLUS -> evaluate(tree.getExpression(), state, exits, next);
            case UNARY_MINUS -> evaluate(tree.getExpression(), state, exits, (after, value) ->
                next.accept(after, value instanceof Value.Real real ? new Value.Real("(Double.neg " + real.term() + ")")
                    : new Value.Num(wrap(isLong(tree), "(neg_ℤ " + number(value, tree) + ")"))));
            case BITWISE_COMPLEMENT -> evaluate(tree.getExpression(), state, exits, (after, value) ->
                next.accept(after, new Value.Num("(negsuc 0 -ℤ " + number(value, tree) + ")")));
            case LOGICAL_COMPLEMENT -> evaluate(tree.getExpression(), state, exits, (after, value) ->
                next.accept(after, new Value.Truth(Formula.not(truth(value, tree)))));
            case PREFIX_INCREMENT, PREFIX_DECREMENT, POSTFIX_INCREMENT, POSTFIX_DECREMENT -> {
                Element target = local(tree.getExpression(), state, true);
                Value before = state.variables().get(target);
                boolean up = tree.getKind() == Tree.Kind.PREFIX_INCREMENT || tree.getKind() == Tree.Kind.POSTFIX_INCREMENT;
                boolean prefix = tree.getKind() == Tree.Kind.PREFIX_INCREMENT || tree.getKind() == Tree.Kind.PREFIX_DECREMENT;
                Value after = new Value.Num(wrap(isLong(target.asType(), tree),
                    "(" + number(before, tree) + (up ? " +ℤ" : " -ℤ") + " (pos 1))"));
                next.accept(state.with(target, after), prefix ? after : before);
            }
            default -> throw unsupported(tree, "this operator");
        }
    }

    private void binary(BinaryTree tree, State state, Exits exits, BiConsumer<State, Value> next) {
        Tree.Kind kind = tree.getKind();
        if (kind == Tree.Kind.CONDITIONAL_AND || kind == Tree.Kind.CONDITIONAL_OR) {
            if (isPure(tree)) {
                Formula left = truth(pure(tree.getLeftOperand(), state), tree);
                Formula right = truth(pure(tree.getRightOperand(), state), tree);
                next.accept(state, new Value.Truth(
                    kind == Tree.Kind.CONDITIONAL_AND ? Formula.and(left, right) : Formula.or(left, right)));
            } else {
                branch(tree, state, exits, s -> next.accept(s, new Value.Truth(Formula.TRUE)),
                    s -> next.accept(s, new Value.Truth(Formula.FALSE)));
            }
            return;
        }
        evaluate(tree.getLeftOperand(), state, exits, (afterLeft, left) ->
            evaluate(tree.getRightOperand(), afterLeft, exits, (after, right) -> {
                if (left instanceof Value.Truth p && right instanceof Value.Truth q) {
                    next.accept(after, new Value.Truth(switch (kind) {
                        case EQUAL_TO -> Formula.iff(p.formula(), q.formula());
                        case NOT_EQUAL_TO, XOR -> Formula.iff(p.formula(), Formula.not(q.formula()));
                        case AND -> Formula.and(p.formula(), q.formula());
                        case OR -> Formula.or(p.formula(), q.formula());
                        default -> throw unsupported(tree, "this operator");
                    }));
                    return;
                }
                if (isReference(tree.getLeftOperand()) && isReference(tree.getRightOperand())) {
                    throw unsupported(tree, "comparing two references");
                }
                String comparison = switch (kind) {
                    case EQUAL_TO -> "==";
                    case NOT_EQUAL_TO -> "!=";
                    case LESS_THAN -> "<";
                    case LESS_THAN_EQUAL -> "<=";
                    case GREATER_THAN -> ">";
                    case GREATER_THAN_EQUAL -> ">=";
                    default -> null;
                };
                if (left instanceof Value.Real || right instanceof Value.Real) {
                    String x = real(left, tree.getLeftOperand());
                    String y = real(right, tree.getRightOperand());
                    next.accept(after, comparison != null ? new Value.Truth(Reals.compare(comparison, x, y)) : operation(tree, kind, x, y));
                    return;
                }
                String l = number(left, tree.getLeftOperand());
                String r = number(right, tree.getRightOperand());
                if (comparison != null) {
                    next.accept(after, new Value.Truth(Formula.compare(comparison, l, r)));
                } else {
                    arithmetic(tree, kind, isLong(tree), l, r, tree.getRightOperand(), after, exits, next);
                }
            }));
    }

    /** Whether `==` compares addresses. An enum constant has only one. */
    private boolean isReference(ExpressionTree tree) {
        TypeMirror type = source.type(path(tree));
        return !type.getKind().isPrimitive()
            && !(type instanceof DeclaredType declared && declared.asElement().getKind() == ElementKind.ENUM);
    }

    private Value.Real operation(Tree tree, Tree.Kind kind, String x, String y) {
        String function = Reals.function(switch (kind) {
            case PLUS -> "+";
            case MINUS -> "-";
            case MULTIPLY -> "*";
            case DIVIDE -> "/";
            case REMAINDER -> "%";
            default -> throw unsupported(tree, "this operator");
        });
        return new Value.Real("(" + function + " " + x + " " + y + ")");
    }

    /** The value of an expression for which {@link #isPure} holds and that holds no conditional expression. */
    private Value pure(ExpressionTree tree, State state) {
        Value[] result = new Value[1];
        evaluate(tree, state, null, (after, value) -> {
            if (after != state || result[0] != null) {
                throw unsupported(tree, "a conditional expression inside '&&' or '||'");
            }
            result[0] = value;
        });
        return result[0];
    }

    private void arithmetic(Tree tree, Tree.Kind kind, boolean isLong, String l, String r, ExpressionTree divisor,
            State state, Exits exits, BiConsumer<State, Value> next) {
        String type = suffix(isLong);
        String term = switch (kind) {
            case PLUS -> wrap(isLong, "(" + l + " +ℤ " + r + ")");
            case MINUS -> wrap(isLong, "(" + l + " -ℤ " + r + ")");
            case MULTIPLY -> wrap(isLong, "(" + l + " *ℤ " + r + ")");
            case DIVIDE -> wrap(isLong, "(" + l + " /ℤ " + r + ")");
            case REMAINDER -> "(" + l + " %ℤ " + r + ")";
            case AND -> "(and_" + type + " " + l + " " + r + ")";
            case OR -> "(or_" + type + " " + l + " " + r + ")";
            case XOR -> "(xor_" + type + " " + l + " " + r + ")";
            case LEFT_SHIFT -> "(shift-left_" + type + " " + l + " " + r + ")";
            case RIGHT_SHIFT -> "(shift-right_" + type + " " + l + " " + r + ")";
            case UNSIGNED_RIGHT_SHIFT -> "(unsigned-shift-right_" + type + " " + l + " " + r + ")";
            default -> throw unsupported(tree, "this operator");
        };
        if ((kind == Tree.Kind.DIVIDE || kind == Tree.Kind.REMAINDER) && !isNonZeroLiteral(divisor)) {
            Formula isZero = Formula.compare("==", r, ZERO);
            exits.onThrow().accept(assume(state, isZero), source.exception("java.lang.ArithmeticException"));
            next.accept(assume(state, Formula.not(isZero)), new Value.Num(term));
        } else {
            next.accept(state, new Value.Num(term));
        }
    }

    private void compoundAssignment(CompoundAssignmentTree tree, State state, Exits exits, BiConsumer<State, Value> next) {
        Element target = local(tree.getVariable(), state, true);
        Value before = state.variables().get(target);
        if (before instanceof Value.Truth) {
            throw unsupported(tree, "a compound assignment to a boolean");
        }
        Tree.Kind kind = switch (tree.getKind()) {
            case PLUS_ASSIGNMENT -> Tree.Kind.PLUS;
            case MINUS_ASSIGNMENT -> Tree.Kind.MINUS;
            case MULTIPLY_ASSIGNMENT -> Tree.Kind.MULTIPLY;
            case DIVIDE_ASSIGNMENT -> Tree.Kind.DIVIDE;
            case REMAINDER_ASSIGNMENT -> Tree.Kind.REMAINDER;
            case AND_ASSIGNMENT -> Tree.Kind.AND;
            case OR_ASSIGNMENT -> Tree.Kind.OR;
            case XOR_ASSIGNMENT -> Tree.Kind.XOR;
            case LEFT_SHIFT_ASSIGNMENT -> Tree.Kind.LEFT_SHIFT;
            case RIGHT_SHIFT_ASSIGNMENT -> Tree.Kind.RIGHT_SHIFT;
            case UNSIGNED_RIGHT_SHIFT_ASSIGNMENT -> Tree.Kind.UNSIGNED_RIGHT_SHIFT;
            default -> throw unsupported(tree, "this operator");
        };
        if (before instanceof Value.Real real) {
            evaluate(tree.getExpression(), state, exits, (after, operand) -> {
                Value value = operation(tree, kind, real.term(), real(operand, tree));
                next.accept(after.with(target, value), value);
            });
            return;
        }
        boolean targetIsLong = isLong(target.asType(), tree);
        boolean isShift = kind == Tree.Kind.LEFT_SHIFT || kind == Tree.Kind.RIGHT_SHIFT
            || kind == Tree.Kind.UNSIGNED_RIGHT_SHIFT;
        // The operation is done in the wider of the two types, except for a shift, and its result is cast back.
        boolean operationIsLong = targetIsLong || !isShift && isLong(tree.getExpression());
        evaluate(tree.getExpression(), state, exits, (evaluated, operand) ->
            arithmetic(tree, kind, operationIsLong, number(before, tree), number(operand, tree),
                tree.getExpression(), evaluated,
                exits, (after, result) -> {
                    Value value = operationIsLong && !targetIsLong
                        ? new Value.Num(wrap(false, number(result, tree))) : result;
                    next.accept(after.with(target, value), value);
                }));
    }

    private void conditional(ConditionalExpressionTree tree, State state, Exits exits, BiConsumer<State, Value> next) {
        TypeMirror type = source.type(path(tree));
        BiConsumer<State, Value> converted = (after, value) -> next.accept(after, convert(value, type));
        if (!isPure(tree) || type.getKind() != TypeKind.INT && type.getKind() != TypeKind.LONG) {
            branch(tree.getCondition(), state, exits,
                s -> evaluate(tree.getTrueExpression(), s, exits, converted),
                s -> evaluate(tree.getFalseExpression(), s, exits, converted));
            return;
        }
        // One new variable instead of two paths, so that the number of paths stays small.
        evaluate(tree.getCondition(), state, exits, (s0, condition) ->
            evaluate(tree.getTrueExpression(), s0, exits, (s1, whenTrue) ->
                evaluate(tree.getFalseExpression(), s1, exits, (s2, whenFalse) -> {
                    Formula formula = truth(condition, tree);
                    Bound chosen = unknown(s2, "choice", type);
                    String symbol = number(chosen.value(), tree);
                    next.accept(assume(chosen.state(), Formula.or(
                        Formula.and(formula, Formula.compare("==", symbol, number(whenTrue, tree))),
                        Formula.and(Formula.not(formula), Formula.compare("==", symbol, number(whenFalse, tree))))),
                        chosen.value());
                })));
    }

    // ---- Calls

    private ExecutableElement method(MethodInvocationTree call) {
        return (ExecutableElement) source.element(path(call));
    }

    /** The object that a method is called on, or null for a static method. */
    private void receiver(MethodInvocationTree call, ExecutableElement method, State state, Exits exits,
            BiConsumer<State, Value> next) {
        if (method.getModifiers().contains(Modifier.STATIC)) {
            if (call.getMethodSelect() instanceof MemberSelectTree select && !isStaticName(select)) {
                throw unsupported(call, "calling a static method on an expression");
            }
            next.accept(state, null);
        } else if (call.getMethodSelect() instanceof MemberSelectTree select) {
            evaluate(select.getExpression(), state, exits, next);
        } else {
            next.accept(state, state.variables().getOrDefault(self, new Value.Opaque()));
        }
    }

    private void arguments(ExecutableElement method, List<? extends ExpressionTree> trees, int index, List<Value> values,
            State state, Exits exits, BiConsumer<State, List<Value>> next) {
        if (index == trees.size()) {
            next.accept(state, values);
            return;
        }
        evaluate(trees.get(index), state, exits, (after, value) -> {
            List<Value> more = new ArrayList<>(values);
            more.add(index < method.getParameters().size() ? convert(value, method.getParameters().get(index).asType()) : value);
            arguments(method, trees, index + 1, more, after, exits, next);
        });
    }

    private void call(ExpressionTree tree, ExecutableElement method, Value object, List<Value> values, State state,
            Exits exits, BiConsumer<State, Value> next) {
        Jdk.Method known = Jdk.find(method);
        if (known != null) {
            List<String> terms = values.stream().map(v -> v instanceof Value.Real r ? r.term() : number(v, tree)).toList();
            Value value = known.value(terms);
            if (known.exceptionUnless() == null) {
                next.accept(state, value);
            } else {
                Formula returns = known.exceptionUnless().apply(terms);
                exits.onThrow().accept(assume(state, Formula.not(returns)), source.exception("java.lang.ArithmeticException"));
                next.accept(assume(state, returns), value);
            }
            return;
        }
        Contract callee = contracts.of(method);
        if (callee == null) {
            throw unsupported(tree, "calling " + method.getEnclosingElement() + "." + method + ", which has no contract");
        }
        if (method.isVarArgs()) {
            throw unsupported(tree, "a method with a variable number of arguments");
        }
        // A method that a subclass can replace has the contract only if every subclass keeps to it. For a method that
        // is checked nobody has promised that; a contract that is assumed is assumed for the subclasses too.
        if (!callee.assumed() && !source.isFixed(method)) {
            throw unsupported(tree, "calling " + method + ", which a subclass can replace");
        }
        calls.add(method);
        Element type = method.getEnclosingElement();
        Map<Element, Value> parameters = new LinkedHashMap<>();
        // Static fields of the same class keep their values.
        initial.forEach((element, value) -> {
            if (source.isStatic(element) && element.getEnclosingElement().equals(type)) {
                parameters.put(element, value);
            }
        });
        if (object != null) {
            parameters.put(type, object instanceof Value.Obj o ? o.as(type.asType()) : object);
        }
        for (int i = 0; i < values.size(); i++) {
            parameters.put(method.getParameters().get(i), values.get(i));
        }
        SpecTranslator before = translator(callee, parameters, parameters, null);
        oblige("call", source.start(tree), "the precondition of " + callee.display(), state, precondition(callee, before));
        if (contracts.isRecursive(contract.element(), method)) {
            if (contract.measure() == null || callee.measure() == null) {
                throw new ContractException(source.start(tree),
                    "A recursive call: " + contract.display() + " and " + callee.display() + " both need a measured_by clause");
            }
            String measure = translator(contract, initial, initial, null).number(contract.measure());
            oblige("measure", source.start(tree), "measured_by decreases", state, Formula.and(
                Formula.compare("<=", ZERO, before.number(callee.measure())),
                Formula.compare("<", before.number(callee.measure()), measure)));
        }
        afterThrow(callee, before, state, exits);

        State returned = state;
        Value result = null;
        Map<Element, Value> post = parameters;
        if (isConstructor(method)) {
            Bound bound = unknown(state, "new", type.asType());
            returned = bound.state();
            result = bound.value();
            post = new LinkedHashMap<>(parameters);
            post.put(type, result);
        } else if (method.getReturnType().getKind() != TypeKind.VOID) {
            Bound bound = unknown(state, method.getSimpleName().toString(), method.getReturnType());
            returned = bound.state();
            result = bound.value();
        }
        SpecTranslator after = translator(callee, post, parameters, isConstructor(method) ? null : result);
        for (Jml.SpecCase spec : callee.cases()) {
            Formula ensures = spec.behavior() == Jml.Behavior.EXCEPTIONAL ? Formula.FALSE
                : Formula.and(spec.ensures().stream().map(c -> after.formula(c.condition())).toList());
            returned = assume(returned, Formula.implies(requires(spec, before), ensures));
        }
        if (!isImpossible(returned)) {
            next.accept(returned, result);
        }
    }

    /** The paths on which the called method throws: one for each exception type that its contract allows. */
    private void afterThrow(Contract callee, SpecTranslator translator, State state, Exits exits) {
        List<TypeMirror> thrown = new ArrayList<>();
        for (Jml.SpecCase spec : callee.cases()) {
            for (TypeMirror type : allowed(callee, spec)) {
                if (thrown.stream().noneMatch(t -> source.isSubtype(t, type) && source.isSubtype(type, t))) {
                    thrown.add(type);
                }
            }
        }
        for (TypeMirror type : thrown) {
            State failed = state;
            for (Jml.SpecCase spec : callee.cases()) {
                boolean possible = allowed(callee, spec).stream()
                    .anyMatch(t -> source.isSubtype(t, type) || source.isSubtype(type, t));
                Formula signals = !possible ? Formula.FALSE : Formula.and(spec.signals().stream()
                    .filter(s -> source.isSubtype(type,
                        callee.source().exception(callee.element(), s.exception(), s.position())))
                    .map(s -> translator.formula(s.condition())).toList());
                failed = assume(failed, Formula.implies(requires(spec, translator), signals));
            }
            if (!isImpossible(failed)) {
                exits.onThrow().accept(failed, type);
            }
        }
    }
}
