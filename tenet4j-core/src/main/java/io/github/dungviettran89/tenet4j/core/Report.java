// SPDX-License-Identifier: Apache-2.0
package io.github.dungviettran89.tenet4j.core;

import java.nio.file.Path;
import java.util.List;

/**
 * What a run found out.
 *
 * @param proved the methods whose contracts are proved
 * @param assumed what the proofs rest on without a proof of its own
 * @param problems what is wrong; the contracts hold only if this is empty
 * @param warnings JML comments that were not read
 */
public record Report(List<Method> proved, List<String> assumed, List<Problem> problems, List<String> warnings) {
    /** A method, and how many obligations its contract gave. */
    public record Method(String type, String method, int obligations, int byLemma) { }

    /**
     * @param obligation the name of the obligation that failed, or null
     * @param statement what AnTT was asked to prove, or null
     */
    public record Problem(Path file, long line, String message, String obligation, String statement) {
        @Override
        public String toString() {
            return file + ":" + line + ": " + message
                + (obligation == null ? "" : " [" + obligation + "]")
                + (statement == null ? "" : "\n" + statement);
        }
    }

    public boolean succeeded() {
        return problems.isEmpty();
    }
}
