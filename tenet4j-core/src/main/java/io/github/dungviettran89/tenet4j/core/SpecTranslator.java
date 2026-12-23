// SPDX-License-Identifier: Apache-2.0
package io.github.dungviettran89.tenet4j.core;

import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.function.Function;
import java.util.function.Supplier;
import java.util.function.UnaryOperator;

/** Translates JML expressions. Their numbers are mathematical integers, which do not wrap. */
final class SpecTranslator {
    /** The value of a name in the state that a clause speaks about, or null if there is none. */
    interface Scope extends Function<String, Value> { }

    private final Scope now;
    private final Scope old;
    private final Value result;
    private final Function<String, Value> constants;
    private final Function<Jml.Logic, String> functions;
    private final UnaryOperator<String> fresh;
    private final Map<String, Value> bound = new HashMap<>();

    SpecTranslator(Scope now, Scope old, Value result, Function<String, Value> constants,
            Function<Jml.Logic, String> functions, UnaryOperator<String> fresh) {
        this.now = now;
        this.old = old;
        this.result = result;
        this.constants = constants;
        this.functions = functions;
        this.fresh = fresh;
    }

    Formula formula(Jml.Expr expression) {
        if (value(expression, now) instanceof Value.Truth truth) {
            return truth.formula();
        }
        throw new ContractException(expression.position(), "Expected a condition, not a number");
    }

    String number(Jml.Expr expression) {
        return number(expression, now);
    }

    /** The condition for each division and each array index in the expression to have a meaning. */
    Formula defined(Jml.Expr expression) {
        return defined(expression, now);
    }

    private Formula defined(Jml.Expr expression, Scope scope) {
        return switch (expression) {
            case Jml.Binary b -> {
                Formula left = defined(b.left(), scope);
                Formula right = defined(b.right(), scope);
                yield switch (b.operator()) {
                    case "&&", "==>" -> Formula.and(left, Formula.implies(formula(b.left(), scope), right));
                    case "||" -> Formula.and(left, Formula.implies(Formula.not(formula(b.left(), scope)), right));
                    case "/", "%" -> {
                        Value divisor = value(b.right(), scope);
                        boolean isSafe = divisor instanceof Value.Real || value(b.left(), scope) instanceof Value.Real
                            || b.right() instanceof Jml.Int i && i.value().signum() != 0;
                        yield Formula.and(List.of(left, right, isSafe ? Formula.TRUE
                            : Formula.compare("!=", ((Value.Num) divisor).term(), "(pos 0)")));
                    }
                    default -> Formula.and(left, right);
                };
            }
            case Jml.Unary u -> defined(u.body(), scope);
            case Jml.Old o -> defined(o.body(), old);
            case Jml.Field f -> defined(f.object(), scope);
            case Jml.Call c -> Formula.and(c.arguments().stream().map(a -> defined(a, scope)).toList());
            case Jml.Logic l -> Formula.and(l.arguments().stream().map(a -> defined(a, scope)).toList());
            case Jml.Index i -> {
                Formula inside = Formula.TRUE;
                if (value(i.array(), scope) instanceof Value.Table table) {
                    String index = number(i.index(), scope);
                    inside = Formula.and(Formula.compare("<=", "(pos 0)", index), Formula.compare("<", index, table.length()));
                }
                yield Formula.and(List.of(defined(i.array(), scope), defined(i.index(), scope), inside));
            }
            case Jml.Quantified q -> quantified(q, true, () -> Formula.and(defined(q.range(), scope),
                Formula.implies(formula(q.range(), scope), defined(q.body(), scope))));
            default -> Formula.TRUE;
        };
    }

    private Formula formula(Jml.Expr expression, Scope scope) {
        if (value(expression, scope) instanceof Value.Truth truth) {
            return truth.formula();
        }
        throw new ContractException(expression.position(), "Expected a condition, not a number");
    }

    private String number(Jml.Expr expression, Scope scope) {
        if (value(expression, scope) instanceof Value.Num number) {
            return number.term();
        }
        throw new ContractException(expression.position(), "Expected a number, not a condition");
    }

    private Value value(Jml.Expr expression, Scope scope) {
        return switch (expression) {
            case Jml.Int i -> new Value.Num(Formula.number(i.value()));
            case Jml.Real r -> new Value.Real(Reals.literal(r.value()));
            case Jml.Call c -> call(c, scope);
            case Jml.Field f -> field(f.position(), value(f.object(), scope), f.name());
            case Jml.Index i -> {
                if (value(i.array(), scope) instanceof Value.Table table) {
                    yield new Value.Num("(" + table.function() + " " + number(i.index(), scope) + ")");
                }
                throw new ContractException(i.position(), "Only a static final array of int or long can have an index in a contract");
            }
            case Jml.Bool b -> new Value.Truth(b.value() ? Formula.TRUE : Formula.FALSE);
            case Jml.Result r -> {
                if (result == null) {
                    throw new ContractException(r.position(), "\\result has no meaning here");
                }
                yield result;
            }
            case Jml.Old o -> value(o.body(), old);
            case Jml.Name n -> name(n, scope);
            case Jml.Logic l -> {
                StringBuilder text = new StringBuilder("(").append(functions.apply(l));
                l.arguments().forEach(a -> text.append(' ').append(argument(a, scope)));
                yield new Value.Num(text.append(')').toString());
            }
            case Jml.Unary u when u.operator().equals("-") && u.body() instanceof Jml.Int i ->
                new Value.Num(Formula.number(i.value().negate()));
            case Jml.Unary u when u.operator().equals("-") && u.body() instanceof Jml.Real r ->
                new Value.Real(Reals.literal(-r.value()));
            case Jml.Unary u when u.operator().equals("-") -> switch (value(u.body(), scope)) {
                case Value.Num n -> new Value.Num("(neg_ℤ " + n.term() + ")");
                case Value.Real r -> new Value.Real("(Double.neg " + r.term() + ")");
                default -> throw new ContractException(u.position(), "Expected a number");
            };
            case Jml.Unary u -> new Value.Truth(Formula.not(formula(u.body(), scope)));
            case Jml.Binary b -> binary(b, scope);
            case Jml.Quantified q -> new Value.Truth(quantified(q, q.universal(), () -> {
                Formula range = formula(q.range(), scope);
                Formula body = formula(q.body(), scope);
                return q.universal() ? Formula.implies(range, body) : Formula.and(range, body);
            }));
        };
    }

    private String argument(Jml.Expr expression, Scope scope) {
        return switch (value(expression, scope)) {
            case Value.Num n -> n.term();
            case Value.Real r -> r.term();
            default -> throw new ContractException(expression.position(), "Expected a number");
        };
    }

    private Value name(Jml.Name name, Scope scope) {
        String[] parts = name.name().split("\\.");
        Value value = bound.get(parts[0]);
        if (value == null) {
            value = scope.apply(parts[0]);
        }
        if (value == null && scope.apply("this") instanceof Value.Obj self) {
            value = self.field(parts[0]);
        }
        if (value == null) {
            value = constants.apply(name.name());
            if (value == null) {
                throw new ContractException(name.position(), "Unknown name in a contract: '" + name.name() + "'");
            }
            return value;
        }
        for (int i = 1; i < parts.length; i++) {
            value = field(name.position(), value, parts[i]);
        }
        return value;
    }

    private static Value field(int position, Value object, String name) {
        Value value = object instanceof Value.Obj o ? o.field(name)
            : object instanceof Value.Table t && name.equals("length") ? new Value.Num(t.length()) : null;
        if (value == null) {
            throw new ContractException(position, "Tenet4J knows no final field '" + name + "' here");
        }
        return value;
    }

    private Value call(Jml.Call call, Scope scope) {
        List<Value> values = call.arguments().stream().map(a -> value(a, scope)).toList();
        if (!values.stream().allMatch(SpecTranslator::isNumber)) {
            throw new ContractException(call.position(), call.method() + " needs numbers");
        }
        String name = call.method().substring(call.method().indexOf('.') + 1);
        boolean isReal = name.equals("sqrt") || values.stream().anyMatch(v -> v instanceof Value.Real);
        if (call.method().startsWith("Double.") || isReal) {
            String function = switch (name) {
                case "isNaN" -> "is_nan";
                case "isFinite" -> "is_finite";
                case "isInfinite" -> "is_infinite";
                default -> name;
            };
            StringBuilder term = new StringBuilder("(Double.").append(function);
            values.forEach(v -> term.append(' ').append(real(v).term()));
            term.append(')');
            return call.method().startsWith("Double.") ? new Value.Truth(new Formula.Flag(term.toString(), true))
                : new Value.Real(term.toString());
        }
        // On integers these are the mathematical functions, which do not overflow.
        String first = ((Value.Num) values.getFirst()).term();
        return new Value.Num(name.equals("abs") ? "(pos (magnitude " + first + "))"
            : "(" + name + "_ℤ " + first + " " + ((Value.Num) values.getLast()).term() + ")");
    }

    private static Value.Real real(Value value) {
        return value instanceof Value.Real r ? r : Reals.of((Value.Num) value);
    }

    private static boolean isNumber(Value value) {
        return value instanceof Value.Num || value instanceof Value.Real;
    }

    private Value binary(Jml.Binary b, Scope scope) {
        Value left = value(b.left(), scope);
        Value right = value(b.right(), scope);
        // As in Java, an integer that meets a double becomes a double.
        boolean isReal = left instanceof Value.Real || right instanceof Value.Real;
        switch (b.operator()) {
            case "+", "-", "*", "/", "%", "<", "<=", ">", ">=":
                if (!isNumber(left) || !isNumber(right)) {
                    throw new ContractException(b.position(), "'" + b.operator() + "' needs two numbers");
                }
                break;
            case "==", "!=":
                if (isNumber(left) && isNumber(right)) {
                    break;
                }
                if (left instanceof Value.Truth l && right instanceof Value.Truth r) {
                    return new Value.Truth(Formula.iff(l.formula(),
                        b.operator().equals("==") ? r.formula() : Formula.not(r.formula())));
                }
                throw new ContractException(b.position(), "Tenet4J cannot compare these two values in a contract");
            default:
                if (!(left instanceof Value.Truth l) || !(right instanceof Value.Truth r)) {
                    throw new ContractException(b.position(), "'" + b.operator() + "' needs two conditions");
                }
                Formula p = l.formula();
                Formula q = r.formula();
                return new Value.Truth(switch (b.operator()) {
                    case "&&" -> Formula.and(p, q);
                    case "||" -> Formula.or(p, q);
                    case "==>" -> Formula.implies(p, q);
                    case "<==>" -> Formula.iff(p, q);
                    case "<=!=>" -> Formula.iff(p, Formula.not(q));
                    default -> throw new ContractException(b.position(), "Unknown operator " + b.operator());
                });
        }
        String function = Reals.function(b.operator());
        if (isReal) {
            String l = real(left).term();
            String r = real(right).term();
            return function == null ? new Value.Truth(Reals.compare(b.operator(), l, r))
                : new Value.Real("(" + function + " " + l + " " + r + ")");
        }
        String l = ((Value.Num) left).term();
        String r = ((Value.Num) right).term();
        return function == null ? new Value.Truth(Formula.compare(b.operator(), l, r))
            : new Value.Num("(" + l + " " + b.operator() + "ℤ " + r + ")");
    }

    /** Binds the names of the quantifier while {@code body} is translated. */
    private Formula quantified(Jml.Quantified q, boolean universal, Supplier<Formula> body) {
        Map<String, Value> saved = new HashMap<>(bound);
        String[] names = q.names().stream().map(fresh).toArray(String[]::new);
        for (int i = 0; i < names.length; i++) {
            bound.put(q.names().get(i), new Value.Num(names[i]));
        }
        Formula result = body.get();
        for (int i = names.length - 1; i >= 0 && !(universal && result.equals(Formula.TRUE)); i--) {
            Formula type = switch (q.type()) {
                case "int" -> new Formula.Range("IsInt", names[i]);
                case "long" -> new Formula.Range("IsLong", names[i]);
                default -> Formula.TRUE;
            };
            result = new Formula.Quantified(universal, names[i], type, result);
        }
        bound.clear();
        bound.putAll(saved);
        return result;
    }
}
