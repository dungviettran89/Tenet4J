# Tenet4J

Tenet4J proves at build time that Java methods meet their contracts, for every
input. You write a contract as a [JML](https://www.openjml.org/) comment. Tenet4J
turns it into proof obligations, and the
[AnTT](https://github.com/anthropics/rattle/tree/main/antt) proof checker proves
them. The build fails if a proof fails. Your compiled classes do not change, and
your project gets no new run-time dependency.

This is an early version. It supports a small part of Java. See
[What it supports](#what-it-supports).

## Requirements

- JDK 21 or later
- Maven 3.9 or later
- Linux on x86-64. The AnTT binary is in the jar, so nothing is downloaded when you check contracts.

## Check a contract

1. Add the plugin to your `pom.xml`:

   ```xml
   <plugin>
     <groupId>io.github.dungviettran89.tenet4j</groupId>
     <artifactId>tenet4j-maven-plugin</artifactId>
     <version>0.1.0-SNAPSHOT</version>
     <executions>
       <execution>
         <goals><goal>verify-contracts</goal></goals>
       </execution>
     </executions>
   </plugin>
   ```

2. Write a contract:

   ```java
   /*@ requires x < Integer.MAX_VALUE;
     @ ensures \result == x + 1;
     @*/
   static int next(int x) {
       return x + 1;
   }
   ```

3. Run the build with the flag:

   ```sh
   mvn compile process-classes -Dtenet4j.verify
   ```

Without `-Dtenet4j.verify` the plugin does nothing.

## Write a contract

| JML | Meaning |
|---|---|
| `requires P;` | The caller must make sure of `P` |
| `ensures P;` | `P` holds when the method returns. `\result` is the returned value |
| `normal_behavior`, `exceptional_behavior`, `also` | Separate cases. An exceptional case must throw |
| `signals (E e) P;`, `signals_only E;` | What holds when the method throws `E`, and what it can throw |
| `loop_invariant P;` | `P` holds before each round of the loop |
| `decreases n;` | `n` gets smaller in each round and is never negative. Each loop needs it |
| `measured_by n;` | `n` gets smaller at each recursive call and is never negative |
| `static invariant P;` | What holds of the static final fields of the class. Assumed |
| `(\forall int x; R; P)`, `(\exists int x; R; P)` | Quantifiers over `int`, `long` and `\bigint` |
| `Math.abs`, `Math.sqrt`, `Math.max`, `Math.min`, `Double.isNaN`, `Double.isFinite`, `Double.isInfinite` | As in Java, but without overflow on integers |
| `\dl_name(x)` | A function from AnTT: `pow`, `gcd`, `lcm`, `unsigned_int`, `unsigned_long`, or one of your own |

Numbers in a contract are mathematical integers, which do not overflow. Numbers in
the Java code wrap, as Java says. A method without `signals` or `throws` must not
throw any exception.

## When a proof fails

AnTT proves many obligations itself with its arithmetic tactics. For each one that
it cannot prove, the build prints the Java line, the name of the obligation and its
statement. Either the contract is wrong, or the proof needs your help.

To help, write a lemma with the same name and type in
`src/main/antt/<package>/<Class>.antt`. AnTT checks that the lemma has the type of
the obligation, so a wrong lemma cannot make a wrong contract pass. Holes and
axioms are refused.

`target/tenet4j/contracts/src` has the generated obligations, and
`target/tenet4j/antt.log` has AnTT's output.

## What it supports

- `int`, `long`, `boolean` and `double` values, and enum constants
- objects, as far as their final fields have one of these types; references are never null
- `static final` arrays of `int` or `long`, and `static final` objects, if a `static invariant` says what they hold
- `if`, `while`, `for`, `switch`, `break`, `continue`, `return`, `throw new`, and `try` with `catch`
- calls of methods and constructors that have a contract, and some methods of `Math`, `Integer`, `Long` and `Double`
- recursion, if each method has a `measured_by` clause

If a method with a contract holds other code, Tenet4J tries to prove that this code
is unreachable, and fails if it cannot. Methods without a contract are not looked at.

## Contracts that are assumed

Tenet4J uses these without a proof, and the build prints a warning for each one:

- a method with the modifier `skipesc`, and an abstract method
- `static invariant` clauses
- contracts in `src/main/jml/<package>/<Class>.jml`, for classes of a library. Such a
  file looks like the Java source with the method signatures alone

## What you must trust

- The generator of obligations in `tenet4j-core`, and its description of Java in
  `tenet4j-core/src/main/resources/antt/java/src/Machine.antt`
- AnTT, and the Java compiler
- That creating an exception does not itself throw. Errors of the virtual machine,
  such as `StackOverflowError`, are not modeled

## Run AnTT directly

```sh
java -jar tenet4j-antt/target/tenet4j-antt-0.1.0-SNAPSHOT.jar check src
java -jar tenet4j-antt/target/tenet4j-antt-0.1.0-SNAPSHOT.jar --home
```

The second command prints the folder that AnTT is unpacked to: by default below
`~/.cache/tenet4j`. Set `TENET4J_HOME` to change it. The folder must allow
execution.

## Build

```sh
mvn install
```

The build downloads the AnTT binary once from this repository's releases and checks
its SHA-256 checksum. To build without a network, pass
`-Dantt.url=file:/path/to/antt-linux-x86_64.tar.gz`.

## Examples

- [Apache Commons Numbers](examples/commons-numbers): `gcd`, `lcm`, `pow` and unsigned
  division in `ArithmeticUtils`
- [A fork of OpenGamma Strata](https://github.com/dungviettran89/Strata): the rounding of
  `Decimal`, and the FX option premium in `BlackFormulaRepository`. The premium is at least
  zero and never NaN, a call is at most the forward, and a put is at most the strike

For lemmas about `double`, use the modules `java.DoubleLaws` and `java.Rounding`.

## License

Apache-2.0. See [NOTICE](NOTICE) for the third-party parts.
