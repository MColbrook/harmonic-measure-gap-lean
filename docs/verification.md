# Verification

The public comparison covers the 15 numbered results of the paper, the two supremum identities of Theorem 1.3, the Brownian path kernel and the equilibrium probability. Lean Comparator accepted all 17 theorem declarations and both constructions. Its export contained 78,687 declarations. Lean's default kernel, con-ron in verified mode and NanoDa each accepted the solution. [Commands and output](verification-output.txt) · [Versions, digests and measurements](verification.json)

## Statement and proof

[Challenge.lean](../Challenge.lean) imports only Mathlib. It specifies both constructions by their mathematical properties and leaves their values and the 17 proofs open for comparison. [Solution.lean](../Solution.lean) imports the proofs directly. It supplies both values and proves the statements with the hypotheses and quantifiers of the challenge. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. All 19 declarations were examined with `#print axioms`. Together their reports give precisely those three axioms. [Configuration](../comparator.json) · [Axiom queries](../Axioms.lean)

Eight additional axiom queries cover the strict form of Bishop's bound, the corresponding lower bound on Bourgain's constant and the exclusion of equality. They also cover the cubic certificate, its two endpoint logarithm bounds and the two finite tables. The command, input and responses appear at the end of the [transcript](verification-output.txt).

The build emits linter notices and deprecation warnings. Its 19 warnings about `sorry` identify exactly the open declarations in `Challenge.lean`. The axiom report is taken from the solution.

Matthew J. Colbrook and Siavash Sadeghi declare that they checked all the Lean statements from the paper against their mathematical formulations. Separate AI reviews examined the challenge against the paper, the theorem headers and proof applications in the solution, and the clarity of the definitions and statement index. The formula review covered 26 numbered equations and 61 unnumbered displays. Some reviewers also contributed supporting lemmas. For this edition the declarations and proofs were compared with the reviewed source text, disregarding comments, blank lines and axiom-report commands. The independent kernel checks apply to the exported proof terms. The [guide to the results](results.md) identifies alternative arguments, specialisations and intermediate claims outside the formal proof. The authorship and review declarations are given in [formalization.yaml](../formalization.yaml).

## The numerical bound in dimension three

Write $C(t,p)$ for the cubic in Lemma 6.1. The proof gives the explicit inequality

$$
C(t,p)\;\ge\;\frac{329}{500}\left(p-\frac{4}{53}t\right)+\frac{1}{20000}
\qquad (0\le t\le2,\quad p\ge-2).
$$

For $t\le 99/500$ an algebraic estimate suffices. For larger $t$, the substitution $g=99/(500t)$ gives $99/1000\le g\le1$. On $-2\le p\le0$, the certificate uses 32 rows and 128 cells in $g$. Lean checks 128 rational lower bounds for the logarithm at Taylor depth 14 and all $32\cdot128\cdot4=16{,}384$ Bernstein coefficient inequalities. Nonnegativity of these coefficients gives the required bound throughout each cell. The half-line $p\ge0$ follows analytically using two logarithm bounds at $99/1000$, checked at depth 20. The finite rational tests use `decide +kernel`. LeanCert's `IntervalRat.mem_logComputable` proves that the rational enclosures contain the real logarithms. [Rational tables](../Proofs/HarmonicMeasure/ScalarFastTables.lean) · [Nonnegative half-line](../Proofs/HarmonicMeasure/ScalarLarge.lean) · [Full-domain proof](../Proofs/HarmonicMeasure/ScalarCertificate.lean)

## Reproduction and resource use

Use the Linux toolchain `leanprover/lean4:v4.35.0`, Lake 5.0.0-src+eb6cafb, Python 3 and `bubblewrap`. The [README](../README.md) includes the dependency-cache command for a new checkout. The measured run started with an empty project build and with the nine pinned dependency checkouts and their compiled objects available read-only. Their revisions and tracked files were checked before and after the run. The project build and the comparison ran with networking disabled. Within that environment Comparator used its standard protected check. The reproduction script locates con-ron and NanoDa in the selected toolchain. [Dependency manifest](../lake-manifest.json) · [Comparison script](../scripts/check.py)

The three commands below ran at the repository root with `LEAN_NUM_THREADS=4` and a soft open-file limit of 65,536. Times are elapsed wall time. Memory is the highest sampled aggregate usage of the entire Linux cgroup during each command.

| Command | Elapsed | Sampled peak |
| --- | ---: | ---: |
| `lake build` | 34 min 51 s | 9.78 GiB |
| `lake env lean Axioms.lean` | 41 s | 6.26 GiB |
| `python3 scripts/check.py` | 14 min 32 s | 16.22 GiB |

The three stages completed in **50 min 06 s**, with a largest sampled usage of **16.22 GiB**. The job had affinity to 16 CPUs, a hard limit of 30 GiB of memory, a pressure threshold of 29 GiB and zero swap. Memory was sampled every half-second. The hard limit applied continuously and the cgroup recorded 0 out-of-memory kills. These measurements cover the build, axiom queries and comparison on this machine. Dependency installation and Palomar's own verifier and page rendering are outside the measurement.

The version 0.4 metadata passed offline validation against the schema at revision `99c678e569c7c4c0772db297c5ddd5e4c9b6322e`. The [machine-readable record](verification.json) identifies the mathematical sources and checking tools by digest. Its input digest is SHA-256 of the UTF-8 lines `<sha256>  <relative path>\n`, in ascending path order with forward slashes. The inputs are all Lean files, the toolchain and Lake files, the Comparator configuration, and the comparison script.
