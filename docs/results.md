# Guide to the results

The public declarations use the namespace `PalomarHarmonic`. Their hypotheses and conclusions are in [Challenge.lean](../Challenge.lean). The links in the table lead to the corresponding statements and proofs in [Solution.lean](../Solution.lean).

## Dimension and approximation

For a finite nonzero measure $\nu$, its upper Hausdorff dimension is the infimum of $\dim_{\mathrm H} A$ over Borel sets $A$ of full $\nu$-measure. Harmonic measure with pole $x$ is the distribution of the first Brownian exit point, restricted to paths with finite exit time. The supremum $D_d$ ranges over proper connected open sets in $\mathbb R^d$ and interior poles with nonzero exit law. This convention includes unbounded domains.

Two objects in the statement are specified by their mathematical properties. The first is a measurable kernel of probability laws on continuous paths, started at each pole, with the joint laws of independent Gaussian increments at every finite sequence of times. The second assigns to each compact nonpolar set a probability on that set which minimises Newtonian energy and has energy equal to reciprocal capacity. The solution constructs both. Exit measures, the dimension supremum, capacities, potentials and heat evolutions are defined by formulas in the statement. In particular, Theorem 1.3 constructs the approximating sets for each given compact nonpolar set. [Brownian kernel](../Challenge.lean#L79) · [Equilibrium probability](../Challenge.lean#L128)

Theorem 1.1 gives $D_d\le d-2/3$ for $d\ge3$. Since $1/(d-1)\le1/2$, this proves the inequality in Bishop's Conjecture 7 strictly. In terms of Bourgain's constant $b_d=d-D_d$, it gives $b_d>1/(d-1)$. Tolsa records the proposed equality of Bishop and Jones in the discussion following Question 6.5. [Bishop's conjecture](https://doi.org/10.1007/978-1-4612-2898-1_7) · [Tolsa's survey](https://doi.org/10.1137/25M1804054) · [Lean proofs of both comparisons and the exclusion of equality](../Proofs/BishopConsequences.lean)

Theorem 1.2 gives $D_3<102/49$. For $m=d-1\ge3$ and $a=e^{-2}$, let $t_m$ be the positive root of $(1+a+2a/m)t_m^2+t_m-a=0$. The finite-dimensional estimate is

$$
D_d\le d-2+\frac{1}{1-t_m}<d-1+e^{-2}.
$$

The proof of the uniform gap transfers an entropy estimate for equilibrium measures to Brownian exit laws by absolute continuity. The sharper bounds use the scalar inequalities on separated self-similar sets and pass to arbitrary compact sets by approximation. In Theorem 6.3 the two-point distribution gives the obstruction for this scalar argument. [Uniform gap](../Proofs/FirstDimensionTheorem.lean) · [Sharper bounds](../Proofs/MainDimensionTheorem.lean) · [Scalar obstruction](../Proofs/HarmonicMeasure/Relaxation/Theorem.lean)

Theorem 1.3 takes an arbitrary compact set $E$ of positive Newtonian capacity. One parent ball works for all the approximants. Each attractor lies in its open half-ball, and the prescribed enlarged closed first-generation balls are pairwise disjoint inside the parent. The formal theorem allows every sequence $A_j\ge2$ of enlargement factors, including the sequences tending to infinity specified in the paper. It gives convergence of capacities, equilibrium probabilities, finite capacitary charges and energies. If $s_j$ is the exact dimension of the $j$th equilibrium probability, then $\liminf_j s_j\ge\overline{\dim}_{\mathrm H}\mu_E$. For each fixed separation factor $A\ge2$, the supremum of these equilibrium dimensions is $D_d$. [Approximation theorem](../Proofs/ArbitraryCompactApproximation.lean) · [Supremum identities](../Proofs/SelfSimilarSupremumIdentities.lean)

## Correspondence with the paper

| Result | Lean declaration | Mathematical content |
| --- | --- | --- |
| Theorem 1.1 | [`theorem_1_1`](../Solution.lean#L31) | The uniform gap in every dimension $d\ge3$. |
| Theorem 1.2 | [`theorem_1_2`](../Solution.lean#L34) | Strict bounds in dimension three and in higher dimensions, with the finite-dimensional root estimate. |
| Theorem 1.3 | [`theorem_1_3`](../Solution.lean#L40) | Self-similar approximation of capacity and of the dimension of equilibrium measure. |
| Theorem 1.3, first identity | [`theorem_1_3_sup_two`](../Solution.lean#L45) | Separated self-similar sets suffice for the dimension supremum. |
| Theorem 1.3, second identity | [`theorem_1_3_sup_any`](../Solution.lean#L50) | The same identity for any fixed enlargement $A\ge2$. |
| Lemma 2.1 | [`lemma_2_1`](../Solution.lean#L55) | Reduction from domain harmonic measure to equilibrium measures of compact nonpolar sets. |
| Lemma 2.2 | [`lemma_2_2`](../Solution.lean#L60) | Two lower estimates for localised derivatives of the vacancy and an upper estimate for the entropy of its Laplacian. |
| Lemma 3.1 | [`lemma_3_1`](../Solution.lean#L75) | The supporting-paraboloid entropy estimate with an error $o(\log(1/\rho))$. |
| Proposition 3.2 | [`proposition_3_2`](../Solution.lean#L85) | The family of dimension bounds for every $0<u<1$, including $D_3\le25/11$. |
| Lemma 4.1 | [`lemma_4_1`](../Solution.lean#L91) | Conditional equilibrium laws on cylinders approach the parent law as separation increases. Conditional child masses have a positive lower bound. |
| Lemma 4.2 | [`lemma_4_2`](../Solution.lean#L103) | Under factor-two ball separation and exact equilibrium dimension $s>d-1$, the gradient integral has the stated limit, and the normal Hessian integral satisfies the stated lower bound. |
| Lemma 4.3 | [`lemma_4_3`](../Solution.lean#L114) | Vanishing energy on the discarded region in the iterated limit and uniform tangent balls on retained word annuli. |
| Proposition 5.1 | [`proposition_5_1`](../Solution.lean#L128) | The upper limit of the weighted curvature integral is nonpositive for every admissible Borel minorant. |
| Lemma 6.1 | [`lemma_6_1`](../Solution.lean#L144) | A uniform positive margin in the cubic inequality for $0\le t\le2$ and $p\ge-2$. |
| Corollary 6.2 | [`corollary_6_2`](../Solution.lean#L148) | The cubic inequality gives the strict three-dimensional bound. |
| Theorem 6.3 | [`theorem_6_3`](../Solution.lean#L151) | The scalar obstruction and its asymptotic value $e^{-2}$, with $1/13\le\mathcal E_2<4/49$. |
| Lemma 7.1 | [`lemma_7_1`](../Solution.lean#L157) | A coupling of the two first hits on the same Brownian path, with both mismatch probabilities tending to zero. |

For Lemma 4.2, the manuscript takes a set supplied by Theorem 1.3, sufficiently separated for Lemma 4.1, and a cutoff equal to one on a sufficiently large ball about the set. The formal result applies more generally to every finite positive homothety system in dimension $d\ge3$ whose attractor $K$ has positive capacity, satisfies `Geometry S 1 2`, and has equilibrium probability of exact dimension $s>d-1$. Here `Geometry S 1 2` means that $K\subset B(0,1/2)$ and the closed images $S_i(\overline{B(0,2)})$ are pairwise disjoint and contained in $B(0,1)$. The cutoff may be any smooth compactly supported $\psi$ with $0\le\psi\le1$ that equals one in a neighbourhood of each point of $K$. Thus the formal hypotheses cover systems obtained independently of Theorem 1.3, with the fixed separation factor two and a cutoff equal to one only near the attractor. Both estimates hold under these broader hypotheses.

In the heat estimates, time is $\rho^2$. For the mass-one equilibrium probability $\mu$, the initial vacancy is $I(\mu)-\Phi*\mu$. Proposition 5.1 allows Borel minorants of at most linear growth satisfying the uniform cutoff bound. Its upper limit takes values in the extended reals. In Lemma 7.1 the finite capacity and mesh conditions are hypotheses, and the matching estimates are conclusions. The distance tolerance is three times the largest radius in the relevant band. The construction in Theorem 1.3 supplies the necessary finite data.

## Supporting calculations and scope

The [source correspondence](correspondence.json) records the domains, constants and conclusions of the numbered results, 40 groups of definitions and constants, 29 supporting or historical claims, and all 87 numbered equations and unnumbered displays. Each formula has a paper locator and the relevant Lean declarations. Of the 87 formulas, 42 match proved statements, 19 fix definitions, and 17 follow from identified checked ingredients with a further specialisation or calculation. Six optional or expository formulas have partial coverage. One formula combines a proved inequality with cited background. Two intermediate estimates belong to an argument for which the Lean proof takes another route.

In particular, the proof of Proposition 3.2 combines a stronger dimension bound with a scalar comparison. The manuscript's refined largest-eigenvalue determinant bound and its subsequent integral involving $C\lambda+\theta L$ are outside that proof. Further differences concern the finite-radius volume specialisation in Section 3, the two word-source lower comparisons in Section 4, and the all-scales curvature-mean formulation of (4.2). For (4.2) the library proves the heat asymptotics and the subsequential consequence used in the dimension estimate. In Section 6 it treats the required weights and moments. The generic convex-minorant corollary of (6.1), the optional exponential comparison in (6.2), and the arbitrary-cutoff restatement in (6.5) have no separate declaration.

The library includes [bounded-domain exhaustion](../Proofs/HarmonicMeasure/BoundedDimensionSupremum.lean), [equivalence of the null sets for different poles](../Proofs/SelfSimilarPoleEquivalence.lean), and the local [affine](../Proofs/AffineHarmonicModel.lean) and [Newtonian](../Proofs/NewtonianHarmonicModel.lean) profiles. Geometric realisation of the two-point distribution in Theorem 6.3 remains open. The product-domain inequality in the introduction, its monotonicity and limit corollary, planar and snowflake results, packing-dimension examples and historical bounds are recorded as background. The formal proofs also use alternative integrated arguments in places where the paper discusses analyticity or a decomposition of singular derivatives.
