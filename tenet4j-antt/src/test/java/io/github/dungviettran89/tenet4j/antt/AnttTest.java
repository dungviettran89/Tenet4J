// SPDX-License-Identifier: Apache-2.0
package io.github.dungviettran89.tenet4j.antt;

import static org.junit.jupiter.api.Assertions.assertEquals;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.Map;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

class AnttTest {
    @TempDir
    Path folder;

    private int check(String statement) throws Exception {
        Antt antt = Antt.install();
        Files.writeString(folder.resolve("antt-project.json"),
            "{\"name\": \"test\", \"src\": \".\", \"mounts\": {\"std\": \"" + antt.library() + "\"}}");
        Files.writeString(folder.resolve("Lib.antt"), """
            from std.Nat use suc, zero, ℕ
            from std.Path use refl, ◌≡◌

            pub claim : %s
            claim = refl
            """.formatted(statement));
        return antt.run(folder, Map.of("ANTT_CACHE_DIR", folder.resolve("cache").toString()),
            List.of("check", "Lib.antt")).exitCode();
    }

    @Test
    void acceptsATrueStatement() throws Exception {
        assertEquals(0, check("suc zero ≡ suc zero"));
    }

    @Test
    void rejectsAFalseStatement() throws Exception {
        assertEquals(1, check("suc zero ≡ zero"));
    }
}
