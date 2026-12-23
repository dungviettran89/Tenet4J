// SPDX-License-Identifier: Apache-2.0
package io.github.dungviettran89.tenet4j.core;

import java.util.LinkedHashMap;
import java.util.Map;

/** The symbolic value of a Java expression. */
sealed interface Value {
    /** An int, a long or the ordinal of an enum constant: an AnTT term of type {@code ℤ}. */
    record Num(String term) implements Value { }

    /** A double: an AnTT term of type {@code Float}. */
    record Real(String term) implements Value { }

    /** A boolean: the condition under which it is true. */
    record Truth(Formula formula) implements Value { }

    /** An object that is not null: what is known of its final fields. */
    record Obj(Map<String, Value> fields) implements Value {
        Obj with(String name, Value value) {
            Map<String, Value> next = new LinkedHashMap<>(fields);
            next.put(name, value);
            return new Obj(next);
        }
    }

    /** An array that nothing writes: an AnTT function from the index, and a term for the length. */
    record Table(String function, String length, boolean isLong) implements Value { }

    /** A value of a type that Tenet4J does not translate. It can only be passed on. */
    record Opaque() implements Value { }
}
