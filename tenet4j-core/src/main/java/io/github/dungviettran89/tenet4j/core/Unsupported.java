// SPDX-License-Identifier: Apache-2.0
package io.github.dungviettran89.tenet4j.core;

/** Java that Tenet4J does not translate. The statement that holds it must be proved unreachable. */
final class Unsupported extends RuntimeException {
    private static final long serialVersionUID = 1L;
    private final int position;

    Unsupported(int position, String what) {
        super(what);
        this.position = position;
    }

    int position() {
        return position;
    }
}
