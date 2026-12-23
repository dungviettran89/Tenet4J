// SPDX-License-Identifier: Apache-2.0
package io.github.dungviettran89.tenet4j.core;

/** A contract that Tenet4J cannot check: wrong JML, or Java that it does not support. */
public final class ContractException extends RuntimeException {
    private static final long serialVersionUID = 1L;
    private final int position;

    ContractException(int position, String message) {
        super(message);
        this.position = position;
    }

    /** The offset in the source file. */
    int position() {
        return position;
    }
}
