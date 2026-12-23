// SPDX-License-Identifier: Apache-2.0
package io.github.dungviettran89.tenet4j.antt;

import java.io.IOException;
import java.io.InputStream;
import java.io.UncheckedIOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.FileAlreadyExistsException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.StandardCopyOption;
import java.util.ArrayList;
import java.util.Comparator;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.Properties;
import java.util.stream.Stream;
import java.util.zip.ZipEntry;
import java.util.zip.ZipInputStream;

/**
 * The AnTT proof checker that this jar carries. {@link #install()} unpacks it once per user, and
 * {@link #run} starts it as a separate process. Nothing is downloaded.
 */
public final class Antt {
    private final Path home;

    private Antt(Path home) {
        this.home = home;
    }

    /** What one run printed (standard output and standard error together), and its exit status. */
    public record Result(int exitCode, String output) { }

    /**
     * Unpacks AnTT into the default folder: the system property {@code tenet4j.home}, else the
     * environment variable {@code TENET4J_HOME}, else {@code ~/.cache/tenet4j}.
     */
    public static Antt install() throws IOException {
        String folder = System.getProperty("tenet4j.home", System.getenv("TENET4J_HOME"));
        return install(folder != null ? Path.of(folder)
            : Path.of(System.getProperty("user.home"), ".cache", "tenet4j"));
    }

    /** Unpacks AnTT below {@code root}, unless this version is there already. The folder must allow execution. */
    public static Antt install(Path root) throws IOException {
        String platform = platform();
        Properties properties = new Properties();
        try (InputStream in = Antt.class.getResourceAsStream("/native/" + platform + ".properties")) {
            if (in == null) {
                throw new IOException("Tenet4J has no AnTT binary for " + platform + ". Supported: linux-x86_64.");
            }
            properties.load(in);
        }
        Path home = root.toAbsolutePath().resolve("antt-" + platform + "-" + properties.getProperty("sha256").substring(0, 16));
        if (!Files.isDirectory(home)) {
            unpack(platform, home);
        }
        return new Antt(home);
    }

    private static String platform() {
        String os = System.getProperty("os.name").toLowerCase(Locale.ROOT);
        String arch = System.getProperty("os.arch").toLowerCase(Locale.ROOT);
        return (os.startsWith("linux") ? "linux" : os.replaceAll("\\s.*", ""))
            + "-" + (arch.equals("amd64") ? "x86_64" : arch);
    }

    // Unpacks beside the target and moves the result into place, so that no other process sees half of it.
    private static void unpack(String platform, Path home) throws IOException {
        Files.createDirectories(home.getParent());
        Path temporary = Files.createTempDirectory(home.getParent(), ".unpack-");
        try {
            try (InputStream in = Antt.class.getResourceAsStream("/native/" + platform + ".zip");
                    ZipInputStream zip = new ZipInputStream(in)) {
                for (ZipEntry entry; (entry = zip.getNextEntry()) != null;) {
                    Path target = temporary.resolve(entry.getName()).normalize();
                    if (!target.startsWith(temporary)) {
                        throw new IOException("Entry outside the archive: " + entry.getName());
                    }
                    if (entry.isDirectory()) {
                        Files.createDirectories(target);
                    } else {
                        Files.createDirectories(target.getParent());
                        Files.copy(zip, target);
                    }
                }
            }
            for (String name : List.of("antt", "antt-core")) {
                if (!temporary.resolve(name).toFile().setExecutable(true)) {
                    throw new IOException("Cannot make " + name + " executable in " + home.getParent());
                }
            }
            try {
                Files.move(temporary, home, StandardCopyOption.ATOMIC_MOVE);
            } catch (FileAlreadyExistsException | java.nio.file.DirectoryNotEmptyException e) {
                // Another process was faster. Its copy is the same.
            }
        } finally {
            deleteTree(temporary);
        }
    }

    private static void deleteTree(Path folder) throws IOException {
        if (!Files.exists(folder)) {
            return;
        }
        try (Stream<Path> files = Files.walk(folder)) {
            files.sorted(Comparator.reverseOrder()).forEach(file -> {
                try {
                    Files.delete(file);
                } catch (IOException e) {
                    throw new UncheckedIOException(e);
                }
            });
        }
    }

    /** The folder that AnTT was unpacked to. */
    public Path home() {
        return home;
    }

    /** AnTT's standard library, for {@code mounts} in an {@code antt-project.json}. */
    public Path library() {
        return home.resolve("lib");
    }

    /** A process builder for {@code antt} with these arguments. */
    public ProcessBuilder command(List<String> arguments) {
        List<String> command = new ArrayList<>();
        command.add(home.resolve("antt").toString());
        command.addAll(arguments);
        return new ProcessBuilder(command);
    }

    /** Runs {@code antt} in {@code folder} and waits for it. */
    public Result run(Path folder, Map<String, String> environment, List<String> arguments)
            throws IOException, InterruptedException {
        ProcessBuilder builder = command(arguments).directory(folder.toFile()).redirectErrorStream(true);
        builder.environment().putAll(environment);
        Process process = builder.start();
        process.getOutputStream().close();
        try {
            String output = new String(process.getInputStream().readAllBytes(), StandardCharsets.UTF_8);
            return new Result(process.waitFor(), output);
        } finally {
            process.destroy();
        }
    }
}
