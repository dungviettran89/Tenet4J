# Example: Apache Commons Numbers

`contracts.patch` adds JML contracts to the 11 `int`, `long` and `boolean` methods
of `ArithmeticUtils`: `gcd`, `lcm`, `pow`, `isPowerOfTwo`, `remainderUnsigned` and
`divideUnsigned`. It does not change any Java code. The three `pow` methods that
use `BigInteger` have no contract, because Tenet4J does not support objects yet.

The patch also adds the plugin to `commons-numbers-core/pom.xml`, and the lemmas in
`commons-numbers-core/src/main/antt`.

To run it, install Tenet4J with `mvn install`, and then:

```sh
./run.sh
```

The contracts give 207 proof obligations. AnTT proves 128 of them by itself, and 79
with a hand-written lemma.

Apache Commons Numbers is a project of the Apache Software Foundation, under
Apache-2.0. This example is not part of that project.
