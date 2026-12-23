// SPDX-License-Identifier: Apache-2.0
package io.github.dungviettran89.tenet4j.core;

/** The AnTT text of doubles and of what Java does with them. */
final class Reals {
    private Reals() { }

    /** {@code fin negative m e} is m * 2^e with an odd m. Zero is {@code fin negative 0 (pos 0)}. */
    static String literal(double value) {
        if (Double.isNaN(value)) {
            return "Double.not-a-number";
        }
        boolean negative = Double.doubleToRawLongBits(value) < 0;
        if (Double.isInfinite(value)) {
            return "(inf " + negative + ")";
        }
        if (value == 0) {
            return "(fin " + negative + " 0 (pos 0))";
        }
        long bits = Double.doubleToRawLongBits(Math.abs(value));
        int biased = (int) (bits >>> 52);
        long fraction = bits & ((1L << 52) - 1);
        long significand = biased == 0 ? fraction : fraction | 1L << 52;
        int exponent = Math.max(biased, 1) - 1075;
        int zeros = Long.numberOfTrailingZeros(significand);
        exponent += zeros;
        return "(fin " + negative + " " + (significand >>> zeros) + " "
            + (exponent >= 0 ? "(pos " + exponent + ")" : "(negsuc " + (-exponent - 1) + ")") + ")";
    }

    /** A comparison. With a NaN only {@code !=} is true, so the negation of {@code <} is not {@code >=}. */
    static Formula compare(String operator, String left, String right) {
        return switch (operator) {
            case ">" -> compare("<", right, left);
            case ">=" -> compare("<=", right, left);
            case "<" -> new Formula.Flag("(Double.lt " + left + " " + right + ")", true);
            case "<=" -> new Formula.Flag("(Double.le " + left + " " + right + ")", true);
            case "==" -> new Formula.Flag("(Double.eq " + left + " " + right + ")", true);
            case "!=" -> new Formula.Flag("(Double.eq " + left + " " + right + ")", false);
            default -> throw new IllegalArgumentException(operator);
        };
    }

    /** The name of the AnTT function for an operator, or null. */
    static String function(String operator) {
        return switch (operator) {
            case "+" -> "Double.add";
            case "-" -> "Double.sub";
            case "*" -> "Double.mul";
            case "/" -> "Double.div";
            case "%" -> "Double.rem";
            default -> null;
        };
    }

    /** The conversion of an int or a long to double. */
    static Value.Real of(Value.Num number) {
        return new Value.Real("(Double.of_int " + number.term() + ")");
    }
}
