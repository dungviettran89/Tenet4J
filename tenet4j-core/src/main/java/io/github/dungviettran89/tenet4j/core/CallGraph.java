// SPDX-License-Identifier: Apache-2.0
package io.github.dungviettran89.tenet4j.core;

import com.sun.source.tree.MethodInvocationTree;
import com.sun.source.tree.NewClassTree;
import com.sun.source.util.TreePath;
import com.sun.source.util.TreePathScanner;
import java.util.HashMap;
import java.util.HashSet;
import java.util.Map;
import java.util.Set;
import javax.lang.model.element.Element;
import javax.lang.model.element.ExecutableElement;

/** Which method with a contract calls which. The body of a method whose contract is assumed does not count. */
final class CallGraph {
    private final Map<ExecutableElement, Set<ExecutableElement>> calls = new HashMap<>();

    CallGraph(Map<ExecutableElement, Contract> contracts) {
        for (Contract contract : contracts.values()) {
            if (contract.assumed()) {
                continue;
            }
            Set<ExecutableElement> called = calls.computeIfAbsent(contract.element(), e -> new HashSet<>());
            new TreePathScanner<Void, Void>() {
                private void add(Element element) {
                    if (element instanceof ExecutableElement method && contracts.containsKey(method)) {
                        called.add(method);
                    }
                }

                @Override
                public Void visitMethodInvocation(MethodInvocationTree tree, Void unused) {
                    add(contract.source().element(getCurrentPath()));
                    return super.visitMethodInvocation(tree, unused);
                }

                @Override
                public Void visitNewClass(NewClassTree tree, Void unused) {
                    add(contract.source().element(getCurrentPath()));
                    return super.visitNewClass(tree, unused);
                }
            }.scan(new TreePath(contract.path(), contract.tree().getBody()), null);
        }
    }

    boolean reaches(ExecutableElement from, ExecutableElement to) {
        return from.equals(to) || reaches(from, to, new HashSet<>());
    }

    private boolean reaches(ExecutableElement from, ExecutableElement to, Set<ExecutableElement> seen) {
        for (ExecutableElement next : calls.getOrDefault(from, Set.of())) {
            if (next.equals(to) || seen.add(next) && reaches(next, to, seen)) {
                return true;
            }
        }
        return false;
    }
}
