// SPDX-License-Identifier: Apache-2.0
package io.github.dungviettran89.tenet4j.core;

import java.math.BigInteger;
import java.util.ArrayList;
import java.util.List;
import java.util.Optional;
import java.util.Set;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

/** Reads method and loop contracts. Whatever it does not know is an error, so that nothing is skipped in silence. */
final class JmlParser {
    private static final Pattern TOKEN = Pattern.compile("\\s*(?:"
        + "(?<real>[0-9]+\\.[0-9]+(?:[eE][-+]?[0-9]+)?[dD]?|[0-9]+(?:[eE][-+]?[0-9]+[dD]?|[dD]))(?![\\w.])"
        + "|(?<number>0[xX][0-9a-fA-F_]+|[0-9][0-9_]*)[lL]?(?![\\w.])"
        + "|(?<word>\\\\?[A-Za-z_$][\\w$]*)"
        + "|(?<symbol><==>|<=!=>|==>|==|!=|<=|>=|&&|\\|\\||[-+*/%!<>();,.=\\[\\]]))");

    private static final Set<String> METHOD_KEYWORDS = Set.of("public", "protected", "private",
        "normal_behavior", "exceptional_behavior", "behavior", "normal_behaviour", "exceptional_behaviour", "behaviour", "also", "requires", "ensures",
        "signals", "signals_only", "assignable", "pure", "skipesc", "measured_by");
    private static final Set<String> CLASS_KEYWORDS = Set.of("static", "invariant");
    private static final Set<String> LOOP_KEYWORDS = Set.of("loop_invariant", "maintaining", "decreases", "decreasing");

    private static final Set<String> CALLS = Set.of("Double.isNaN", "Double.isFinite", "Double.isInfinite",
        "Math.abs", "Math.sqrt", "Math.max", "Math.min");

    private final String text;
    private final int end;
    private int at;
    private String token;
    private String kind;
    private int position;

    /** Reads {@code text} from {@code start} to {@code end}: a part of {@link JmlScanner#jml}. */
    JmlParser(String text, int start, int end) {
        this.text = text;
        this.end = end;
        this.at = start;
        advance();
    }

    static boolean isKeyword(String word) {
        return METHOD_KEYWORDS.contains(word) || LOOP_KEYWORDS.contains(word) || CLASS_KEYWORDS.contains(word);
    }

    String firstToken() {
        return token;
    }

    private void advance() {
        Matcher matcher = TOKEN.matcher(text).region(at, end);
        if (text.substring(at, end).isBlank()) {
            kind = "end";
            token = "";
            position = end;
        } else if (matcher.lookingAt()) {
            kind = matcher.group("real") != null ? "real" : matcher.group("number") != null ? "number" : matcher.group("word") != null ? "word" : "symbol";
            token = matcher.group(kind);
            position = matcher.start(kind);
            at = matcher.end();
        } else {
            while (Character.isWhitespace(text.charAt(at))) {
                at++;
            }
            throw new ContractException(at, "JML that Tenet4J does not support: '" + text.charAt(at) + "'");
        }
    }

    private boolean accept(String expected) {
        if (!token.equals(expected)) {
            return false;
        }
        advance();
        return true;
    }

    private void expect(String expected) {
        if (!accept(expected)) {
            throw new ContractException(position,
                "Expected '" + expected + "' but found " + (token.isEmpty() ? "the end of the contract" : "'" + token + "'"));
        }
    }

    private String word() {
        if (!kind.equals("word") || token.startsWith("\\")) {
            throw new ContractException(position, "Expected a name but found '" + token + "'");
        }
        String result = token;
        advance();
        return result;
    }

    private String qualifiedName() {
        StringBuilder name = new StringBuilder(word());
        while (accept(".")) {
            name.append('.').append(word());
        }
        return name.toString();
    }

    /** Whether this is a clause of the class, and not of the method that follows. */
    boolean isInvariant() {
        while (accept("public") || accept("protected") || accept("private")) { }
        return token.equals("static") || token.equals("invariant");
    }

    /** Reads {@code static invariant} clauses. */
    List<Jml.Clause> staticInvariants() {
        List<Jml.Clause> invariants = new ArrayList<>();
        while (!kind.equals("end")) {
            int start = position;
            while (accept("public") || accept("protected") || accept("private")) { }
            if (!accept("static")) {
                throw new ContractException(start, "Tenet4J supports only static invariants. Use requires and ensures instead");
            }
            expect("invariant");
            invariants.add(new Jml.Clause(start, expression()));
            expect(";");
        }
        return invariants;
    }

    Jml.MethodSpec method() {
        boolean assumed = false;
        while (true) {
            if (accept("skipesc")) {
                assumed = true;
            } else if (!accept("pure")) {
                break;
            }
        }
        List<Jml.SpecCase> cases = new ArrayList<>();
        do {
            cases.add(specCase());
        } while (accept("also"));
        if (!kind.equals("end")) {
            throw new ContractException(position, "JML that Tenet4J does not support in a method contract: '" + token + "'");
        }
        return new Jml.MethodSpec(cases, assumed);
    }

    private Jml.SpecCase specCase() {
        int start = position;
        while (accept("public") || accept("protected") || accept("private") || accept("pure")) { }
        Jml.Behavior behavior = accept("normal_behavior") || accept("normal_behaviour") ? Jml.Behavior.NORMAL
            : accept("exceptional_behavior") || accept("exceptional_behaviour") ? Jml.Behavior.EXCEPTIONAL : Jml.Behavior.ANY;
        if (behavior == Jml.Behavior.ANY && !accept("behavior")) {
            accept("behaviour");
        }
        List<Jml.Clause> requires = new ArrayList<>();
        List<Jml.Clause> ensures = new ArrayList<>();
        List<Jml.Signals> signals = new ArrayList<>();
        Optional<List<String>> signalsOnly = Optional.empty();
        Jml.Expr measure = null;
        while (true) {
            int clause = position;
            if (accept("requires")) {
                requires.add(new Jml.Clause(clause, expression()));
            } else if (accept("ensures")) {
                if (behavior == Jml.Behavior.EXCEPTIONAL) {
                    throw new ContractException(clause, "exceptional_behavior cannot have an ensures clause");
                }
                ensures.add(new Jml.Clause(clause, expression()));
            } else if (token.equals("signals") || token.equals("signals_only")) {
                if (behavior == Jml.Behavior.NORMAL) {
                    throw new ContractException(clause, "normal_behavior cannot have a " + token + " clause");
                }
                if (accept("signals")) {
                    expect("(");
                    String exception = qualifiedName();
                    if (!token.equals(")")) {
                        word();
                    }
                    expect(")");
                    signals.add(new Jml.Signals(clause, exception, token.equals(";") ? new Jml.Bool(clause, true) : expression()));
                } else {
                    advance();
                    List<String> types = new ArrayList<>(signalsOnly.orElse(List.of()));
                    do {
                        types.add(qualifiedName());
                    } while (accept(","));
                    signalsOnly = Optional.of(types);
                }
            } else if (measure == null && accept("measured_by")) {
                measure = expression();
            } else if (accept("assignable")) {
                // A method that writes a field or an array is not supported, so every such clause holds.
                if (!accept("\\nothing") && !accept("\\strictly_nothing")) {
                    throw new ContractException(position, "Tenet4J supports only 'assignable \\nothing'");
                }
            } else {
                return new Jml.SpecCase(start, behavior, requires, ensures, signals, signalsOnly, measure);
            }
            expect(";");
        }
    }

    Jml.LoopSpec loop() {
        int start = position;
        List<Jml.Clause> invariants = new ArrayList<>();
        Jml.Clause decreases = null;
        while (!kind.equals("end")) {
            int clause = position;
            if (accept("loop_invariant") || accept("maintaining")) {
                invariants.add(new Jml.Clause(clause, expression()));
            } else if (decreases == null && (accept("decreases") || accept("decreasing"))) {
                decreases = new Jml.Clause(clause, expression());
            } else {
                throw new ContractException(clause, "JML that Tenet4J does not support in a loop contract: '" + token + "'");
            }
            expect(";");
        }
        if (decreases == null) {
            throw new ContractException(start, "The loop needs a decreases clause, which proves that it ends");
        }
        return new Jml.LoopSpec(start, invariants, decreases);
    }

    private Jml.Expr expression() {
        Jml.Expr left = implication();
        while (token.equals("<==>") || token.equals("<=!=>")) {
            left = binary(left, this::implication);
        }
        return left;
    }

    private interface Level {
        Jml.Expr read();
    }

    private Jml.Expr binary(Jml.Expr left, Level right) {
        int start = position;
        String operator = token;
        advance();
        return new Jml.Binary(start, operator, left, right.read());
    }

    private Jml.Expr implication() {
        Jml.Expr left = leveled(0);
        return token.equals("==>") ? binary(left, this::implication) : left;
    }

    private static final List<Set<String>> LEVELS = List.of(Set.of("||"), Set.of("&&"), Set.of("==", "!="),
        Set.of("<", "<=", ">", ">="), Set.of("+", "-"), Set.of("*", "/", "%"));

    private Jml.Expr leveled(int level) {
        if (level == LEVELS.size()) {
            return unary();
        }
        Jml.Expr left = leveled(level + 1);
        while (LEVELS.get(level).contains(token)) {
            left = binary(left, () -> leveled(level + 1));
        }
        return left;
    }

    private Jml.Expr unary() {
        int start = position;
        if (accept("-")) {
            return new Jml.Unary(start, "-", unary());
        }
        if (accept("!")) {
            return new Jml.Unary(start, "!", unary());
        }
        Jml.Expr result = primary();
        while (token.equals(".") || token.equals("[")) {
            int at = position;
            if (accept(".")) {
                result = new Jml.Field(at, result, word());
            } else {
                advance();
                result = new Jml.Index(at, result, expression());
                expect("]");
            }
        }
        return result;
    }

    private Jml.Expr primary() {
        int start = position;
        if (kind.equals("number")) {
            String digits = token.replace("_", "");
            advance();
            if (digits.length() > 1 && digits.startsWith("0") && !digits.toLowerCase().startsWith("0x")) {
                throw new ContractException(start, "Tenet4J does not support octal numbers in contracts");
            }
            if (!digits.toLowerCase().startsWith("0x")) {
                return new Jml.Int(start, new BigInteger(digits));
            }
            // As in Java, a hexadecimal literal gives the bits: 0xFFFFFFFF is -1.
            boolean isLong = isLong(start);
            BigInteger bits = new BigInteger(digits.substring(2), 16);
            if (bits.bitLength() > (isLong ? 64 : 32)) {
                throw new ContractException(start, "The hexadecimal number is too large" + (isLong ? "" : ". Add an L for a long"));
            }
            return new Jml.Int(start, BigInteger.valueOf(isLong ? bits.longValue() : bits.intValue()));
        }
        if (kind.equals("real")) {
            double value = Double.parseDouble(token);
            advance();
            return new Jml.Real(start, value);
        }
        if (accept("(")) {
            Jml.Expr body = token.equals("\\forall") || token.equals("\\exists") ? quantified() : expression();
            expect(")");
            return body;
        }
        if (accept("true")) {
            return new Jml.Bool(start, true);
        }
        if (accept("false")) {
            return new Jml.Bool(start, false);
        }
        if (accept("\\result")) {
            return new Jml.Result(start);
        }
        if (accept("\\old")) {
            expect("(");
            Jml.Expr body = expression();
            expect(")");
            return new Jml.Old(start, body);
        }
        if (token.startsWith("\\dl_")) {
            String name = token.substring(4);
            advance();
            expect("(");
            List<Jml.Expr> arguments = new ArrayList<>();
            do {
                arguments.add(expression());
            } while (accept(","));
            expect(")");
            return new Jml.Logic(start, name, arguments);
        }
        if (kind.equals("word") && !token.startsWith("\\")) {
            String name = qualifiedName();
            if (CALLS.contains(name)) {
                expect("(");
                List<Jml.Expr> arguments = new ArrayList<>();
                do {
                    arguments.add(expression());
                } while (accept(","));
                expect(")");
                if (arguments.size() != (name.equals("Math.max") || name.equals("Math.min") ? 2 : 1)) {
                    throw new ContractException(start, "Wrong number of arguments for " + name);
                }
                return new Jml.Call(start, name, arguments);
            }
            return new Jml.Name(start, name);
        }
        throw new ContractException(start, "JML that Tenet4J does not support: '" + token + "'");
    }

    /** Whether the number that starts here ends in an L. */
    private boolean isLong(int start) {
        int i = start;
        while (i < end && Character.isLetterOrDigit(text.charAt(i)) || i < end && text.charAt(i) == '_') {
            i++;
        }
        return Character.toUpperCase(text.charAt(i - 1)) == 'L';
    }

    private Jml.Expr quantified() {
        int start = position;
        boolean universal = token.equals("\\forall");
        advance();
        String type = token;
        if (!accept("int") && !accept("long") && !accept("\\bigint")) {
            throw new ContractException(position, "Tenet4J quantifies only over int, long and \\bigint");
        }
        List<String> names = new ArrayList<>();
        do {
            names.add(word());
        } while (accept(","));
        expect(";");
        Jml.Expr range = accept(";") ? new Jml.Bool(start, true) : expression();
        if (accept(";")) {
            return new Jml.Quantified(start, universal, type, names, range, expression());
        }
        return new Jml.Quantified(start, universal, type, names, new Jml.Bool(start, true), range);
    }
}
