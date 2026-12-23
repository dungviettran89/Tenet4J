// SPDX-License-Identifier: Apache-2.0
package io.github.dungviettran89.tenet4j.core;

import java.math.BigInteger;
import java.util.ArrayList;
import java.util.List;
import java.util.stream.Collectors;

/**
 * A statement about a Java state, and its text in AnTT. Numbers are AnTT terms of type {@code ℤ}.
 * {@link #not} works classically: it pushes the negation down to the comparisons.
 */
sealed interface Formula {
    Formula TRUE = new Constant(true);
    Formula FALSE = new Constant(false);

    String text();

    record Constant(boolean value) implements Formula {
        @Override
        public String text() {
            return value ? "Unit {0}" : "⊥";
        }
    }

    /** {@code operator} is one of ==, !=, < and <=. */
    record Compare(String operator, String left, String right) implements Formula {
        @Override
        public String text() {
            String symbol = switch (operator) {
                case "==" -> "≡";
                case "!=" -> "≢";
                case "<" -> "<ℤ";
                default -> "≤ℤ";
            };
            return "(" + left + " " + symbol + " " + right + ")";
        }
    }

    /** A Boolean variable, or its negation. */
    record Flag(String name, boolean value) implements Formula {
        @Override
        public String text() {
            return "(" + name + " ≡ " + value + ")";
        }
    }

    /** That a number fits into a Java type: {@code predicate} is IsInt or IsLong. */
    record Range(String predicate, String term) implements Formula {
        @Override
        public String text() {
            return "(" + predicate + " " + term + ")";
        }
    }

    record And(List<Formula> parts) implements Formula {
        @Override
        public String text() {
            return parts.stream().map(Formula::text).collect(Collectors.joining(" × ", "(", ")"));
        }
    }

    record Or(Formula left, Formula right) implements Formula {
        @Override
        public String text() {
            return "(" + left.text() + " ⊎ " + right.text() + ")";
        }
    }

    record Implies(Formula premise, Formula conclusion) implements Formula {
        @Override
        public String text() {
            return "(" + premise.text() + " → " + conclusion.text() + ")";
        }
    }

    record Not(Formula body) implements Formula {
        @Override
        public String text() {
            return "(" + body.text() + " → ⊥)";
        }
    }

    record Quantified(boolean universal, String name, Formula range, Formula body) implements Formula {
        @Override
        public String text() {
            String binder = "((" + name + " : ℤ) " + (universal ? "→ " : "× ");
            return binder + (range.equals(TRUE) ? "" : range.text() + (universal ? " → " : " × ")) + body.text() + ")";
        }
    }

    static Formula compare(String operator, String left, String right) {
        return switch (operator) {
            case ">" -> new Compare("<", right, left);
            case ">=" -> new Compare("<=", right, left);
            case "==", "!=", "<", "<=" -> new Compare(operator, left, right);
            default -> throw new IllegalArgumentException(operator);
        };
    }

    static Formula and(List<Formula> parts) {
        List<Formula> kept = new ArrayList<>();
        for (Formula part : parts) {
            if (part.equals(FALSE)) {
                return FALSE;
            } else if (part instanceof And and) {
                kept.addAll(and.parts);
            } else if (!part.equals(TRUE)) {
                kept.add(part);
            }
        }
        return kept.isEmpty() ? TRUE : kept.size() == 1 ? kept.getFirst() : new And(List.copyOf(kept));
    }

    static Formula and(Formula left, Formula right) {
        return and(List.of(left, right));
    }

    static Formula or(Formula left, Formula right) {
        if (left.equals(TRUE) || right.equals(TRUE)) {
            return TRUE;
        }
        return left.equals(FALSE) ? right : right.equals(FALSE) ? left : new Or(left, right);
    }

    static Formula implies(Formula premise, Formula conclusion) {
        if (premise.equals(FALSE) || conclusion.equals(TRUE)) {
            return TRUE;
        }
        return premise.equals(TRUE) ? conclusion : new Implies(premise, conclusion);
    }

    static Formula iff(Formula left, Formula right) {
        return and(implies(left, right), implies(right, left));
    }

    static Formula not(Formula formula) {
        return switch (formula) {
            case Constant c -> c.value ? FALSE : TRUE;
            case Compare c -> switch (c.operator) {
                case "==" -> new Compare("!=", c.left, c.right);
                case "!=" -> new Compare("==", c.left, c.right);
                case "<" -> new Compare("<=", c.right, c.left);
                default -> new Compare("<", c.right, c.left);
            };
            case Flag f -> new Flag(f.name, !f.value);
            case And a -> a.parts.stream().map(Formula::not).reduce(FALSE, Formula::or);
            case Or o -> and(not(o.left), not(o.right));
            case Implies i -> and(i.premise, not(i.conclusion));
            case Not n -> n.body;
            case Range r -> new Not(r);
            case Quantified q -> new Not(q);
        };
    }

    /** The AnTT text of an integer. */
    static String number(BigInteger value) {
        return value.signum() >= 0 ? "(pos " + value + ")" : "(negsuc " + value.not() + ")";
    }
}
