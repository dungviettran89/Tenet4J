// SPDX-License-Identifier: Apache-2.0
package io.github.dungviettran89.tenet4j.core;

import java.util.LinkedHashMap;
import java.util.Map;
import javax.lang.model.element.TypeElement;
import javax.lang.model.element.VariableElement;
import javax.lang.model.type.DeclaredType;
import javax.lang.model.type.TypeMirror;
import javax.lang.model.util.ElementFilter;

/** The symbolic value of a Java expression. */
sealed interface Value {
    /** An int, a long or the ordinal of an enum constant: an AnTT term of type {@code ℤ}. */
    record Num(String term) implements Value { }

    /** A double: an AnTT term of type {@code Float}. */
    record Real(String term) implements Value { }

    /** A boolean: the condition under which it is true. */
    record Truth(Formula formula) implements Value { }

    /**
     * An object that is not null: what is known of its final fields. A class can hide a field of its superclass, so a
     * name means a field only together with a type.
     *
     * @param type the static type of the expression
     */
    record Obj(TypeMirror type, Map<VariableElement, Value> fields) implements Value {
        Obj with(VariableElement field, Value value) {
            Map<VariableElement, Value> next = new LinkedHashMap<>(fields);
            next.put(field, value);
            return new Obj(type, next);
        }

        Obj as(TypeMirror other) {
            return new Obj(other, fields);
        }

        /** The value of the field that the name means in the static type, or null. */
        Value field(String name) {
            for (TypeMirror t = type; t instanceof DeclaredType declared; t = ((TypeElement) declared.asElement()).getSuperclass()) {
                for (VariableElement field : ElementFilter.fieldsIn(declared.asElement().getEnclosedElements())) {
                    if (field.getSimpleName().contentEquals(name)) {
                        return fields.get(field);
                    }
                }
            }
            return null;
        }
    }

    /** An array that nothing writes: an AnTT function from the index, and a term for the length. */
    record Table(String function, String length, boolean isLong) implements Value { }

    /** A value of a type that Tenet4J does not translate. It can only be passed on. */
    record Opaque() implements Value { }
}
