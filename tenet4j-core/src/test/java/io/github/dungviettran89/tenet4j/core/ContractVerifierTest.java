// SPDX-License-Identifier: Apache-2.0
package io.github.dungviettran89.tenet4j.core;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

import io.github.dungviettran89.tenet4j.antt.Antt;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;

class ContractVerifierTest {
    /** Shared by the tests, so that AnTT checks its libraries once. */
    @TempDir
    static Path shared;

    @TempDir
    Path folder;

    private Report verify(String members) throws Exception {
        write("java/Sample.java", "class Sample {\n" + members + "\n}\n");
        return verify();
    }

    private void write(String file, String text) throws Exception {
        Files.createDirectories(folder.resolve(file).getParent());
        Files.writeString(folder.resolve(file), text);
    }

    private Report verify() throws Exception {
        return ContractVerifier.verify(Antt.install(), new ContractVerifier.Request(
            List.of(folder.resolve("java")), List.of(), folder.resolve("antt"), folder.resolve("jml"), shared));
    }

    @ParameterizedTest
    @ValueSource(strings = {
        // Overflow is excluded by the precondition.
        """
        /*@ requires x < Integer.MAX_VALUE; ensures \\result == x + 1; */
        static int next(int x) { return x + 1; }
        """,
        // Overflow wraps.
        """
        /*@ requires x == Integer.MAX_VALUE; ensures \\result == Integer.MIN_VALUE; */
        static int next(int x) { return x + 1; }
        """,
        // Division rounds toward zero.
        """
        /*@ requires y != 0 && y != -1; ensures \\result == x / y; */
        static int divide(int x, int y) { return x / y; }
        """,
        """
        /*@ public normal_behavior requires x >= 0; ensures \\result == x;
          @ also public exceptional_behavior requires x < 0; signals_only IllegalArgumentException; @*/
        static int check(int x) { if (x < 0) { throw new IllegalArgumentException("negative: " + x); } return x; }
        """,
        """
        //@ requires n >= 0;
        //@ ensures \\result == n;
        static int count(int n) {
            int i = 0;
            /*@ loop_invariant 0 <= i && i <= n;
              @ decreases n - i; @*/
            while (i < n) { i++; }
            return i;
        }
        """,
        """
        /*@ requires x > Integer.MIN_VALUE; ensures \\result >= 0 && (\\result == x || \\result == -x); */
        static int abs(int x) { return x < 0 ? -x : x; }
        /*@ requires x > Integer.MIN_VALUE; ensures \\result >= 1; */
        static long above(int x) { return abs(x) + 1L; }
        """,
        """
        /*@ ensures \\result <==> x > 0 && y > 0; */
        static boolean both(int x, int y) { return x > 0 && y > 0; }
        """,
        """
        static class C { final int x; /*@ ensures this.x == x; */ C(int x) { this.x = x; }
            /*@ ensures \\result == x; */ final int m() { return x; } }
        static class D extends C { final int x; D(int a, int b) { super(a); this.x = b; } }
        /*@ ensures \\result == c.x; */ static int get(C c) { return c.x; }
        /*@ ensures \\result == c.x; */ static int f(D d, C c) { return get(d) - get(d) + c.m(); }
        """,
        // Objects with final fields.
        """
        private final int size;
        /*@ requires size >= 0; ensures this.size == size; */
        Sample(int size) { this.size = size; }
        /*@ requires 0 <= size && size < 100; ensures \\result.size == size + 1; */
        private Sample bigger() { return size < 0 ? this : new Sample(size + 1); }
        """,
        // A table, and what the class says of it.
        """
        private static final long[] TABLE = {1, 10, 100};
        /*@ static invariant TABLE.length == 3 && TABLE[0] == 1 && TABLE[1] == 10 && TABLE[2] == 100; */
        /*@ requires 0 <= i && i < 2; ensures i == 0 ==> \\result == 10; */
        static long next(int i) { return TABLE[i + 1]; }
        """,
        """
        /*@ requires mode != java.math.RoundingMode.UP;
          @ ensures \\result == 0 || mode == java.math.RoundingMode.DOWN; */
        static int choose(java.math.RoundingMode mode) {
            switch (mode) {
                case UP: return 2;
                case DOWN: return 1;
                default: return 0;
            }
        }
        """,
        // Falls through.
        """
        /*@ ensures x == 1 || x == 2 ==> \\result == 5; ensures x == 3 ==> \\result == 7; */
        static int fall(int x) {
            int r = 0;
            switch (x) { case 1: case 2: r = 5; break; case 3: r = 3; default: r += 4; }
            return r;
        }
        """,
        """
        /*@ requires y != 0 || x == 0; ensures y == 0 ==> \\result == -1; */
        static int safe(int x, int y) {
            try { return x / y; } catch (IllegalStateException | ArithmeticException e) { return -1; }
        }
        """,
        """
        /*@ requires n >= 0; ensures \\result == n; measured_by n; */
        static int count(int n) { return n == 0 ? 0 : 1 + count(n - 1); }
        """,
        // Code that Tenet4J cannot translate, but that is never reached.
        """
        /*@ requires x >= 0; ensures \\result == x; */
        static int parse(int x) { if (x < 0) { return Integer.parseInt("1"); } return x; }
        """,
        """
        /*@ requires !Double.isNaN(x); ensures \\result >= 0; */
        static double positive(double x) { return Math.max(x, 0d); }
        """,
        """
        /*@ ensures Double.isNaN(x) ==> \\result == 1; ensures x >= 0 ==> \\result == 2; */
        static int compare(double x) { return x < 0 ? 0 : x >= 0 ? 2 : 1; }
        """,
        "/*@ requires x > Integer.MIN_VALUE; ensures \\result == Math.abs(x); */ static int f(int x) { return x < 0 ? -x : x; }",
        "/*@ requires !Double.isNaN(Math.sqrt(x)); ensures \\result == Math.sqrt(x); */ static double f(double x) { return Math.sqrt(x); }",
        "/*@ ensures \\result == 0xFFFFFFFF; */ static int f() { return -1; }"})
    void provesTrueContracts(String members) throws Exception {
        Report report = verify(members);
        assertTrue(report.succeeded(), report.problems()::toString);
        assertFalse(report.proved().isEmpty());
    }

    @ParameterizedTest
    @ValueSource(strings = {
        // Overflows at the largest int.
        "/*@ ensures \\result == x + 1; */ static int next(int x) { return x + 1; }",
        "/*@ ensures \\result >= 0; */ static int abs(int x) { return Math.abs(x); }",
        "/*@ ensures \\result == Math.abs(x); */ static int abs(int x) { return Math.abs(x); }",
        // -2^31 / -1 wraps.
        "/*@ requires y != 0; ensures \\result == x / y; */ static int divide(int x, int y) { return x / y; }",
        // Can throw.
        "/*@ public normal_behavior ensures true; */ static int divide(int x, int y) { return x / y; }",
        "/*@ ensures true; */ static int divide(int x, int y) { return x / y; }",
        // Throws only for some of the arguments that the contract says it throws for.
        """
        /*@ public exceptional_behavior requires x <= 0; signals_only ArithmeticException; */
        static int check(int x) { if (x < 0) { throw new ArithmeticException(); } return x; }
        """,
        // Does not end.
        """
        /*@ ensures false; */
        static int spin(int x) {
            /*@ loop_invariant true; decreases x; */
            while (true) { }
        }
        """,
        // The invariant does not hold on entry.
        """
        /*@ ensures \\result == 1; */
        static int one(int x) {
            int i = 0;
            /*@ loop_invariant i == 1; decreases 0; */
            while (false) { }
            return i;
        }
        """,
        // The body changes what the invariant says.
        """
        /*@ requires n >= 0; ensures \\result == 0; */
        static int count(int n) {
            int i = 0;
            /*@ loop_invariant i == 0; decreases n - i; */
            while (i < n) { i++; }
            return i;
        }
        """,
        // The precondition of the called method does not hold.
        """
        /*@ requires x > 0; ensures \\result == x; */ static int positive(int x) { return x; }
        /*@ ensures \\result == x; */ static int any(int x) { return positive(x); }
        """,
        "/*@ ensures \\result <==> x > 0; */ static boolean both(int x, int y) { return x > 0 && y > 0; }",
        // The object of a call is evaluated too.
        """
        static final int K = 1;
        static Sample boom(int v) { throw new IllegalStateException(); }
        /*@ normal_behavior ensures \\result == 1; */ static int viaField() { return boom(0).K; }
        """,
        """
        static Sample boom(int v) { throw new IllegalStateException(); }
        /*@ ensures \\result == x; */ static int id(int x) { return x; }
        /*@ normal_behavior ensures \\result == 5; */
        static int lost(int x) { x = 5; int r = boom(x = 7).id(x); return r; }
        """,
        "/*@ ensures \\result != 0xFFFFFFFF; */ static int f(int x) { return x; }",
        "/*@ ensures \\result / 0 == x / (x - x); */ static int f(int x) { return x; }",
        "/*@ ensures \\result == 1 / x; */ static int f(int x) { return x == 0 ? 0 : 1 / x; }",
        "//@ ensuers \\result == 1;\nstatic int typo() { return 2; }",
        "static int f(int x) {\n//@ assert x > 0;\nreturn 2; }",
        "/*@ normal_behaviour ensures \\result == x; */ static int f(int x, int y) throws ArithmeticException { int z = x / y; return x; }",
        // An index outside the table.
        """
        private static final long[] TABLE = {1, 10};
        /*@ static invariant TABLE.length == 2; */
        /*@ requires i >= 0; ensures true; */ static long at(int i) { return TABLE[i]; }
        """,
        // The table has other values than the contract says.
        """
        private static final long[] TABLE = {1, 10};
        /*@ static invariant TABLE.length == 2 && TABLE[0] == 1; */
        /*@ ensures \\result == 10; */ static long at() { return TABLE[1]; }
        """,
        // The constructor does not do what it says.
        """
        private final int size;
        /*@ ensures this.size == size; */ Sample(int size) { this.size = size + 1; }
        """,
        // Falls through, although the contract says that it does not.
        """
        /*@ ensures x == 1 ==> \\result == 1; */
        static int fall(int x) { int r = 0; switch (x) { case 1: r = 1; case 2: r = 2; } return r; }
        """,
        // The exception is not of the type that is caught.
        """
        /*@ ensures true; */
        static int f(int x, int y) { try { return x / y; } catch (IllegalStateException e) { return -1; } }
        """,
        // Recursion that does not end.
        "/*@ ensures false; measured_by n; */ static int count(int n) { return count(n); }",
        "/*@ ensures false; measured_by n; */ static int count(int n) { return count(n - 1); }",
        """
        static class C { final int x; /*@ ensures this.x == x; */ C(int x) { this.x = x; }
            /*@ ensures \\result == x; */ final int m() { return x; } }
        static class D extends C { final int x; D(int a, int b) { super(a); this.x = b; } }
        /*@ ensures \\result == c.x; */ static int get(C c) { return c.x; }
        /*@ ensures \\result == d.x; */ static int f(D d) { C c = d; return c.x; }
        """,
        """
        static class C { final int x; /*@ ensures this.x == x; */ C(int x) { this.x = x; }
            /*@ ensures \\result == x; */ final int m() { return x; } }
        static class D extends C { final int x; D(int a, int b) { super(a); this.x = b; } }
        /*@ ensures \\result == c.x; */ static int get(C c) { return c.x; }
        /*@ ensures \\result == d.x; */ static int f(D d) { return ((C) d).x; }
        """,
        """
        static class C { final int x; /*@ ensures this.x == x; */ C(int x) { this.x = x; }
            /*@ ensures \\result == x; */ final int m() { return x; } }
        static class D extends C { final int x; D(int a, int b) { super(a); this.x = b; } }
        /*@ ensures \\result == c.x; */ static int get(C c) { return c.x; }
        /*@ ensures \\result == d.x; */ static int f(D d) { return d.m(); }
        """,
        """
        static class C { final int x; /*@ ensures this.x == x; */ C(int x) { this.x = x; }
            /*@ ensures \\result == x; */ final int m() { return x; } }
        static class D extends C { final int x; D(int a, int b) { super(a); this.x = b; } }
        /*@ ensures \\result == c.x; */ static int get(C c) { return c.x; }
        /*@ ensures \\result == d.x; */ static int f(D d) { return get(d); }
        """,
        """
        static class C { final int x; /*@ ensures this.x == x; */ C(int x) { this.x = x; }
            /*@ ensures \\result == x; */ final int m() { return x; } }
        static class D extends C { final int x; D(int a, int b) { super(a); this.x = b; } }
        /*@ ensures \\result == c.x; */ static int get(C c) { return c.x; }
        /*@ ensures true; */ static int f(C c) { return ((D) c).x; }
        """,
        // Initializers run in the constructor.
        """
        static int zero = 0;
        static class I { final int a; final int b = 1 / zero;
            /*@ normal_behavior ensures this.a == 1; */ I() { this.a = 1; } }
        """,
        """
        static class J { final int a; { if (true) { throw new IllegalStateException(); } }
            /*@ normal_behavior ensures this.a == 1; */ J() { this.a = 1; } }
        """,
        // Another method can write an array that it gets.
        """
        /*@ skipesc ensures true; */ static void scribble(int[] a) { a[0] = a[0] + 1; }
        /*@ requires a.length > 0; ensures \\result == 0; */
        static int param(int[] a) { int x = a[0]; scribble(a); return a[0] - x; }
        """,
        // A NaN is neither below zero nor above.
        "/*@ ensures \\result >= 0; */ static double positive(double x) { return Math.max(x, 0d); }",
        "/*@ ensures \\result; */ static boolean total(double x) { return x < 0 || x >= 0; }",
        "/*@ ensures \\result == x; */ static double same(double x) { return x; }",
        "/*@ requires x > 0; ensures \\result > x; */ static double more(double x) { return x + 1d; }"})
    void refusesFalseContracts(String members) throws Exception {
        Report report = verify(members);
        assertFalse(report.succeeded());
        assertTrue(report.proved().isEmpty());
    }

    @ParameterizedTest
    @ValueSource(strings = {
        "/*@ ensures \\result == 1; */ static int f(int x) { return x == 0 ? 1 : f(x - 1); }",
        "static int state; /*@ ensures true; */ static int f() { return state++; }",
        "/*@ ensures true; */ static int f(int[] a) { return a[0]; }",
        "/*@ ensures true; */ static float f(float x) { return x * 2f; }",
        "/*@ ensures true; */ static int f(int x) { while (x > 0) { x--; } return x; }",
        "/*@ ensures true; */ static int f(int x) { return g(x); } static int g(int x) { return x; }",
        "/*@ ensures y == 1; */ static int f(int x) { return x; }",
        "/*@ ensures \\result == x */ static int f(int x) { return x; }",
        "/*@ ensures \\dl_unknown(x) == 1; */ static int f(int x) { return x; }",
        "/*@ ensures true; */ int field;"})
    void reportsWhatItDoesNotSupport(String members) throws Exception {
        assertFalse(verify(members).succeeded());
    }

    @Test
    void aVariableOfAnEndedBlockIsNotInScopeOfAnInvariant() throws Exception {
        Report report = verify("""
            /*@ ensures false; */
            static int f(int n) {
                { int t = 0; }
                /*@ loop_invariant t == 0; decreases 0; */
                while (n > 0) { int t = 1; n = 0; }
                return n;
            }
            """);
        assertTrue(report.problems().getFirst().message().contains("Unknown name"), report.problems()::toString);
    }

    @Test
    void usesAHandWrittenLemmaOnlyIfItsTypeMatches() throws Exception {
        String contract = "/*@ ensures \\result == x; */ static int same(int x) { return x; }";
        Files.createDirectories(folder.resolve("antt"));
        Files.writeString(folder.resolve("antt/Sample.antt"), """
            from java.Integer use pos, ℤ
            from java.Machine use IsInt
            from std.Path use refl, ◌≡◌

            pub same_int_post_1 : (x : ℤ) → IsInt x → x ≡ x
            same_int_post_1 x h = refl
            """);
        Report report = verify(contract);
        assertTrue(report.succeeded(), report.problems()::toString);
        assertEquals(1, report.proved().getFirst().byLemma());

        assertFalse(verify(contract.replace("== x", "== x + 1")).succeeded());
    }

    @Test
    void refusesAxiomsAndHoles() throws Exception {
        String contract = "/*@ ensures \\result == x + 1; */ static int same(int x) { return x; }";
        Files.createDirectories(folder.resolve("antt"));
        for (String body : List.of("axiom pub same_int_post_1 : %s", "pub same_int_post_1 : %s\nsame_int_post_1 = ?")) {
            Files.writeString(folder.resolve("antt/Sample.antt"), """
                from java.Integer use pos, ℤ, ◌+ℤ◌
                from java.Machine use IsInt
                from std.Path use ◌≡◌

                """ + body.formatted("(x : ℤ) → IsInt x → x ≡ x +ℤ pos 1") + "\n");
            assertFalse(verify(contract).succeeded());
            String log = Files.readString(shared.resolve("antt.log"));
            assertTrue(log.contains(body.startsWith("axiom") ? "axiom" : "hole"), log);
            assertFalse(log.contains("Parse:"), log);
        }
    }

    @Test
    void warnsAboutACommentThatOnlyLooksLikeJml() throws Exception {
        Report report = verify("//@Override\nstatic int f(int x) { return x; }");
        assertTrue(report.succeeded());
        assertEquals(1, report.warnings().size());
    }

    @Test
    void aContractNamesFunctionsAndExceptionsAsItsOwnFileDoes() throws Exception {
        write("antt/p/B.antt", "from java.Integer use pos, ℤ\n\nabbrev pub one : ℤ → ℤ\none k = pos 7\n");
        write("antt/p/C.antt", "from java.Integer use pos, ℤ\n\nabbrev pub one : ℤ → ℤ\none k = pos 9\n");
        write("java/p/B.java",
            "package p; public class B { /*@ ensures \\result == \\dl_one(x); */ public static int f(int x) { return 7; } }");
        String caller = "package p; class C { /*@ ensures \\result == 9; */ static int h() { return B.f(3); } }";
        write("java/p/C.java", caller);
        assertFalse(verify().succeeded());
        write("java/p/C.java", caller.replace("== 9", "== 7"));
        Report report = verify();
        assertTrue(report.succeeded(), report.problems()::toString);

        write("java/q/E.java", "package q; public class E extends RuntimeException { }");
        write("java/r/E.java", "package r; public class E extends RuntimeException { }");
        write("java/q/B.java", "package q; public class B { /*@ exceptional_behavior signals_only E; */"
            + " public static int f(int x) { throw new E(); } }");
        write("java/r/C.java", "package r; class C { /*@ exceptional_behavior signals_only E; */"
            + " static int g(int x) { return q.B.f(x); } }");
        assertFalse(verify().succeeded());
    }

    @Test
    void readsLibraryContractsAndReportsThemAsAssumed() throws Exception {
        write("jml/java/lang/Math.jml", """
            package java.lang;
            public class Math {
                /*@ ensures x > 0 && x < 100 ==> !Double.isNaN(\\result); */
                public static double log(double x);
            }
            """);
        String method = "/*@ requires x > 1 && x < 9; ensures \\result >= 0; */"
            + " static double f(double x) { return Math.max(0d, Math.log(x)); }";
        Report report = verify(method);
        assertTrue(report.succeeded(), report.problems()::toString);
        assertEquals(List.of("the contract of java.lang.Math.log(double)"), report.assumed());
        assertFalse(verify(method.replace("x > 1", "x > -1")).succeeded());

        write("jml/java/lang/Math.jml", "package java.lang; public class Math {"
            + " /*@ ensures true; */ public static double logarithm(double x); }");
        assertFalse(verify(method).succeeded());
    }

    @Test
    void reportsWhatSkipescAndStaticInvariantsAssume() throws Exception {
        Report report = verify("""
            static final Sample ZERO = new Sample();
            final int size = 0;
            /*@ static invariant ZERO.size == 0; */
            /*@ skipesc ensures \\result == 1; */ static int one() { return Integer.parseInt("1"); }
            /*@ ensures \\result == 1; */ static int f() { return one() + ZERO.size; }
            """);
        assertTrue(report.succeeded(), report.problems()::toString);
        assertEquals(1, report.proved().size());
        assertEquals(2, report.assumed().size());

        report = verify("/*@ skipesc ensures \\result == 1; */ static int never() { return 2; }");
        assertEquals(1, report.assumed().size());

        report = verify("""
            private static final int[] TABLE = {1};
            /*@ requires i == 0 && TABLE.length > 0; ensures \\result == TABLE[0]; */
            static int at(int i) { return TABLE[i]; }
            """);
        assertTrue(report.succeeded(), report.problems()::toString);
        assertEquals(List.of("that nothing writes the array Sample.TABLE"), report.assumed());
    }
}
