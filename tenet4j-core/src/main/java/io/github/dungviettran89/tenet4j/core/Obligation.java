// SPDX-License-Identifier: Apache-2.0
package io.github.dungviettran89.tenet4j.core;

import java.util.ArrayList;
import java.util.List;

/**
 * One statement that AnTT must prove.
 *
 * @param name its name in the generated AnTT module
 * @param position the offset in the Java file that it is about
 * @param description what it says, for the report
 * @param context the variables and hypotheses, each with its AnTT type
 * @param goal the AnTT text of the conclusion
 */
record Obligation(String name, int position, String description, List<Binder> context, String goal) {
    record Binder(String name, String type) { }

    String statement() {
        StringBuilder text = new StringBuilder(name).append(" :");
        String arrow = "";
        for (Binder binder : context) {
            text.append("\n    ").append(arrow).append('(').append(binder.name).append(" : ").append(binder.type).append(')');
            arrow = "→ ";
        }
        return text.append("\n    ").append(arrow).append(goal).append('\n').toString();
    }

    String clauseHead() {
        List<String> words = new ArrayList<>(List.of(name));
        context.forEach(binder -> words.add(binder.name));
        return String.join(" ", words);
    }
}
