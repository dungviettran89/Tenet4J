// SPDX-License-Identifier: Apache-2.0
package io.github.dungviettran89.tenet4j.antt;

import java.util.List;

/** Runs AnTT from the command line: {@code java -jar tenet4j-antt.jar check src}. */
public final class Main {
    private Main() { }

    public static void main(String[] arguments) throws Exception {
        Antt antt = Antt.install();
        if (arguments.length == 1 && arguments[0].equals("--home")) {
            System.out.println(antt.home());
            return;
        }
        System.exit(antt.command(List.of(arguments)).inheritIO().start().waitFor());
    }
}
