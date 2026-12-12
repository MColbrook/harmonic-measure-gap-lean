# A dimension-independent gap for harmonic measure

**Matthew J. Colbrook and Siavash Sadeghi**

This repository contains the Lean 4 formalisation of [*A dimension-independent gap for harmonic measure*](https://arxiv.org/abs/2612.11001v1). The theorem and lemma numbers agree with the paper.

Let $D_d$ be the supremum of the upper Hausdorff dimensions of harmonic measure over domains in $\mathbb R^d$ and interior poles with nonzero exit measure. For every $d\ge 3$,

$$
D_d \le d-\frac23 < d-\frac{1}{d-1}.
$$

This proves Bishop's conjectured upper bound with a strict inequality. It also rules out the sharp value $d-D_d=1/(d-1)$ proposed by Bishop and Jones. The quantitative estimates are $D_3<102/49$ and $D_d<d-1+e^{-2}$ for $d\ge4$. The proof in dimension three includes a rational certificate for a cubic inequality on an unbounded strip.

A second principal result concerns equilibrium measures. In every dimension $d\ge3$, each compact nonpolar set $E$ has separated self-similar approximations $K_j$ whose capacities converge to that of $E$. Their equilibrium probabilities converge weakly to the equilibrium probability of $E$. Each approximating measure is exact dimensional, and the lower limit of its dimensions is at least the upper Hausdorff dimension of the limiting measure.

## Reading the formalisation

[Challenge.lean](Challenge.lean) gives the definitions and the 17 statements, including the two supremum identities in Theorem 1.3. [Solution.lean](Solution.lean) proves the same statements using the supporting [Lean library](Proofs/). The [guide to the results](docs/results.md) identifies the mathematical content of each declaration and describes the scope of the proofs.

## Checking the proofs

With the toolchain selected by [lean-toolchain](lean-toolchain), run the following commands at the repository root on Linux. Mathlib and its dependencies are fixed in [lake-manifest.json](lake-manifest.json).

```sh
export LEAN_NUM_THREADS=4
ulimit -Sn 65536
lake exe cache get
lake build
lake env lean Axioms.lean
python3 scripts/check.py
```

The [verification record](docs/verification.md) gives the commands, axiom reports, independent kernel results and numerical certificate details. [Attribution and licences](docs/attribution.md) identifies the mathematical libraries used in the proofs. The authors' statement review and the use of AI in development and review are described in [formalization.yaml](formalization.yaml).
