// SPDX-License-Identifier: Apache-2.0
package io.github.dungviettran89.tenet4j.maven;

import io.github.dungviettran89.tenet4j.antt.Antt;
import io.github.dungviettran89.tenet4j.core.ContractVerifier;
import io.github.dungviettran89.tenet4j.core.Report;
import java.io.File;
import java.io.IOException;
import java.nio.file.Path;
import java.util.List;
import org.apache.maven.plugin.AbstractMojo;
import org.apache.maven.plugin.MojoExecutionException;
import org.apache.maven.plugin.MojoFailureException;
import org.apache.maven.plugins.annotations.LifecyclePhase;
import org.apache.maven.plugins.annotations.Mojo;
import org.apache.maven.plugins.annotations.Parameter;
import org.apache.maven.plugins.annotations.ResolutionScope;

/**
 * Proves that the methods of this module meet their JML contracts. It does nothing unless
 * {@code -Dtenet4j.verify} is given.
 */
@Mojo(name = "verify-contracts", defaultPhase = LifecyclePhase.PROCESS_CLASSES,
    requiresDependencyResolution = ResolutionScope.COMPILE, threadSafe = true)
public final class VerifyContractsMojo extends AbstractMojo {
    /** Whether to prove the contracts. */
    @Parameter(property = "tenet4j.verify", defaultValue = "false")
    private boolean verify;

    /** The folder of hand-written AnTT lemmas. */
    @Parameter(property = "tenet4j.proofs", defaultValue = "${project.basedir}/src/main/antt")
    private File proofs;

    /** The folder of .jml files: contracts for classes of libraries. They are assumed, not proved. */
    @Parameter(property = "tenet4j.library", defaultValue = "${project.basedir}/src/main/jml")
    private File library;

    @Parameter(defaultValue = "${project.compileSourceRoots}", readonly = true)
    private List<String> sourceRoots;

    @Parameter(defaultValue = "${project.compileClasspathElements}", readonly = true)
    private List<String> classpath;

    @Parameter(defaultValue = "${project.build.directory}/tenet4j", readonly = true)
    private File work;

    @Override
    public void execute() throws MojoExecutionException, MojoFailureException {
        if (!verify) {
            getLog().debug("Contracts are not checked. Use -Dtenet4j.verify to check them.");
            return;
        }
        Report report;
        try {
            report = ContractVerifier.verify(Antt.install(), new ContractVerifier.Request(
                sourceRoots.stream().map(Path::of).toList(), classpath.stream().map(Path::of).toList(),
                proofs.toPath(), library.toPath(), work.toPath()));
        } catch (IOException e) {
            throw new MojoExecutionException("Tenet4J could not run", e);
        } catch (InterruptedException e) {
            Thread.currentThread().interrupt();
            throw new MojoExecutionException("Tenet4J was interrupted", e);
        }
        report.warnings().forEach(getLog()::warn);
        report.problems().forEach(problem -> getLog().error(problem.toString()));
        if (!report.succeeded()) {
            throw new MojoFailureException(report.problems().size() + " contract problem(s). See the errors above, and "
                + work.toPath().resolve("antt.log"));
        }
        for (Report.Method method : report.proved()) {
            getLog().info("Proved " + method.type() + "." + method.method() + ": " + method.obligations()
                + " obligations, " + method.byLemma() + " by a lemma");
        }
        report.assumed().forEach(assumption -> getLog().warn("Assumed, not proved: " + assumption));
        getLog().info("Tenet4J proved the contracts of " + report.proved().size() + " method(s)");
    }
}
