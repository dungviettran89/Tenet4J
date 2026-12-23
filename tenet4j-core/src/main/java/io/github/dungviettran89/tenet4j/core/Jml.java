// SPDX-License-Identifier: Apache-2.0
package io.github.dungviettran89.tenet4j.core;

import java.math.BigInteger;
import java.util.List;
import java.util.Optional;

/** The parts of the Java Modeling Language (JML) that Tenet4J reads. Each node has its offset in the source. */
final class Jml {
    private Jml() { }

    enum Behavior { NORMAL, EXCEPTIONAL, ANY }

    record Clause(int position, Expr condition) { }

    record Signals(int position, String exception, Expr condition) { }

    /** A method contract. If it is {@code assumed}, the body is not checked ({@code skipesc}). */
    record MethodSpec(List<SpecCase> cases, boolean assumed) { }

    /**
     * {@code signalsOnly} is empty if the case has no {@code signals_only} clause, and {@code measure} is null if it
     * has no {@code measured_by} clause.
     */
    record SpecCase(int position, Behavior behavior, List<Clause> requires, List<Clause> ensures,
            List<Signals> signals, Optional<List<String>> signalsOnly, Expr measure) { }

    record LoopSpec(int position, List<Clause> invariants, Clause decreases) { }

    sealed interface Expr {
        int position();
    }

    record Int(int position, BigInteger value) implements Expr { }

    /** A floating-point literal. */
    record Real(int position, double value) implements Expr { }

    record Bool(int position, boolean value) implements Expr { }

    /** A variable, or a constant such as {@code Integer.MIN_VALUE}. */
    record Name(int position, String name) implements Expr { }

    record Result(int position) implements Expr { }

    record Field(int position, Expr object, String name) implements Expr { }

    record Index(int position, Expr array, Expr index) implements Expr { }

    /** One of the methods of Math and Double that a contract can call. */
    record Call(int position, String method, List<Expr> arguments) implements Expr { }

    record Old(int position, Expr body) implements Expr { }

    /** {@code \dl_name(arguments)}: a function of the AnTT library. */
    record Logic(int position, String name, List<Expr> arguments) implements Expr { }

    record Unary(int position, String operator, Expr body) implements Expr { }

    record Binary(int position, String operator, Expr left, Expr right) implements Expr { }

    record Quantified(int position, boolean universal, String type, List<String> names, Expr range, Expr body)
        implements Expr { }
}
