// SPDX-License-Identifier: Apache-2.0
package io.github.dungviettran89.tenet4j.core;

import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.function.Function;
import javax.lang.model.element.ExecutableElement;
import javax.lang.model.element.TypeElement;

/** What Tenet4J knows about methods of the JDK. These descriptions are trusted: they follow the Javadoc. */
final class Jdk {
    private Jdk() { }

    /**
     * @param result makes the value from the AnTT term of the result
     * @param template the AnTT term of the result. {@code %1$s} is the first argument.
     * @param exceptionUnless the condition to return, or null if the method always returns.
     *     Else it throws an ArithmeticException.
     */
    record Method(Function<String, Value> result, String template, Function<List<String>, Formula> exceptionUnless) {
        Value value(List<String> arguments) {
            return result.apply(template.formatted(arguments.toArray()));
        }
    }

    private static final Map<String, Method> METHODS = new HashMap<>();

    private static void number(String method, String template) {
        METHODS.put(method, new Method(Value.Num::new, template, null));
    }

    private static void real(String method, String template) {
        METHODS.put(method, new Method(Value.Real::new, template, null));
    }

    private static void exact(String method, String predicate, String template) {
        METHODS.put(method, new Method(Value.Num::new, template,
            arguments -> new Formula.Range(predicate, template.formatted(arguments.toArray()))));
    }

    private static void unsigned(String method, String template) {
        METHODS.put(method, new Method(Value.Num::new, template,
            arguments -> Formula.compare("!=", arguments.get(1), "(pos 0)")));
    }

    static {
        for (String type : List.of("int", "long")) {
            String box = type.equals("int") ? "java.lang.Integer." : "java.lang.Long.";
            String predicate = type.equals("int") ? "IsInt" : "IsLong";
            String two = "(" + type + "," + type + ")";
            number("java.lang.Math.max" + two, "(max_ℤ %1$s %2$s)");
            number("java.lang.Math.min" + two, "(min_ℤ %1$s %2$s)");
            number("java.lang.Math.abs(" + type + ")", "(wrap_" + type + " (pos (magnitude %1$s)))");
            number(box + "signum(" + type + ")", "(signum_ℤ %1$s)");
            number(box + "numberOfTrailingZeros(" + type + ")", "(trailing-zeros_" + type + " %1$s)");
            exact("java.lang.Math.addExact" + two, predicate, "(%1$s +ℤ %2$s)");
            exact("java.lang.Math.subtractExact" + two, predicate, "(%1$s -ℤ %2$s)");
            exact("java.lang.Math.multiplyExact" + two, predicate, "(%1$s *ℤ %2$s)");
            exact("java.lang.Math.negateExact(" + type + ")", predicate, "(neg_ℤ %1$s)");
            unsigned(box + "divideUnsigned" + two, "(divide-unsigned_" + type + " %1$s %2$s)");
            unsigned(box + "remainderUnsigned" + two, "(remainder-unsigned_" + type + " %1$s %2$s)");
        }
        real("java.lang.Math.max(double,double)", "(Double.max %1$s %2$s)");
        real("java.lang.Math.min(double,double)", "(Double.min %1$s %2$s)");
        real("java.lang.Math.abs(double)", "(Double.abs %1$s)");
        real("java.lang.Math.sqrt(double)", "(Double.sqrt %1$s)");
        METHODS.put("java.lang.Double.isNaN(double)", new Method(
            term -> new Value.Truth(new Formula.Flag(term, true)), "(Double.is_nan %1$s)", null));
    }

    static Method find(ExecutableElement method) {
        return METHODS.get(((TypeElement) method.getEnclosingElement()).getQualifiedName() + "." + method);
    }
}
