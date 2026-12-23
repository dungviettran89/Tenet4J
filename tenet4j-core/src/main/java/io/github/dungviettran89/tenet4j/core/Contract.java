// SPDX-License-Identifier: Apache-2.0
package io.github.dungviettran89.tenet4j.core;

import com.sun.source.tree.MethodTree;
import com.sun.source.tree.Tree;
import com.sun.source.util.TreePath;
import java.util.List;
import java.util.Map;
import javax.lang.model.element.ExecutableElement;

/**
 * A method that has a contract, and the contracts of its loops.
 *
 * @param assumed whether the contract is used without a proof: {@code skipesc}, a method without a body, or a method
 *     of a library
 */
record Contract(JavaSource source, ExecutableElement element, MethodTree tree, TreePath path, List<Jml.SpecCase> cases,
        Map<Tree, Jml.LoopSpec> loops, boolean assumed) {

    /** For example {@code gcd_int_int}. The names of the obligations begin with it. */
    String id() {
        String name = element.getSimpleName().toString();
        StringBuilder id = new StringBuilder(name.equals("<init>") ? "new" : name.replace('$', '_'));
        element.getParameters().forEach(p -> {
            String type = p.asType().toString().replaceAll("<.*>", "");
            id.append('_').append(type.substring(type.lastIndexOf('.') + 1).replaceAll("[^A-Za-z0-9]", ""));
        });
        return id.toString();
    }

    /** For example {@code gcd(int,int)}. */
    String display() {
        return element.toString();
    }

    /** What {@code measured_by} says, or null. */
    Jml.Expr measure() {
        return cases.stream().map(Jml.SpecCase::measure).filter(m -> m != null).findFirst().orElse(null);
    }
}
