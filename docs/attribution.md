# Attribution and licences

The project code is distributed under the [Apache License 2.0](../LICENSE). The following libraries supply proofs used in the formalisation. Sources included in this repository retain their upstream licences and author credits. The [file concordance](libraries.csv) identifies the original file and revision for each included library module and for the adaptations described below. It gives the upstream Git blob ID or SHA-256 digest and the SHA-256 digest of the local file.

| Library | Contribution | Licence |
| --- | --- | --- |
| Mathlib contributors | Measure theory, probability, integration, potential-theoretic tools, Hausdorff dimension and real analysis. Mathlib is a Lake dependency at revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. | Apache-2.0 |
| MarkovProcess, Scott Armstrong and contributors | 152 modules on continuous Brownian paths, hitting and stopping times, and the strong Markov property. | [Apache-2.0](../licenses/MarkovProcess-LICENSE) |
| EllipticRegularityLean, Scott Armstrong, Tuomo Kuusi, Amélie Loher and contributors | 152 modules from PDEFoundation on Euclidean and Sobolev spaces and elliptic analysis. | [Apache-2.0](../licenses/EllipticRegularityLean-LICENSE) |
| bm-compact, Murat Akman | 138 modules on variational capacity, weak gradients, minimisers and flux. The Newtonian local model also uses Akman's derivatives of radial powers. | [MIT](../licenses/Akman-MIT-LICENSE) |
| FractalGeometry, Sascha Troscheit and contributors | 18 modules on ergodic theorems and symbolic dynamics, including results of Birkhoff, Maker, and Shannon–McMillan–Breiman. | [Apache-2.0](../licenses/FractalGeometry-LICENSE) and [upstream notice](../licenses/FractalGeometry-NOTICE) |
| ExactOverlaps, Kittle and Kogler | Bernoulli block and head–tail arguments for the one-sided shift. Copyright © 2026 Constantin Kogler. | [BSD Zero Clause](../licenses/ExactOverlaps-LICENSE) |
| LeanCert contributors | Seven modules on rational intervals, Taylor enclosures and their soundness. | [Apache-2.0](../licenses/LeanCert-LICENSE) |

The FractalGeometry notice describes the upstream distribution. The concordance identifies the subset used here. The exact revisions and repository locations for all seven libraries are also given in [formalization.yaml](../formalization.yaml).

## Adaptations

The Bernoulli sequence construction adapts Kittle and Kogler's `SelfSimilar/BernoulliBlocks.lean` and `SelfSimilar/BernoulliHeadTail.lean` to prefixes of arbitrary finite length. It proves the block law, shift invariance, the prefix cylinder formula and independence of the prefix and tail. The finite-alphabet weight measure adapts the weighted sum of point masses, singleton formula and probability proof from FractalGeometry's `Symbolic/BernoulliMeasure.lean`. [Bernoulli sequence](../Proofs/HarmonicMeasure/BernoulliSequence.lean) · [Finite weights](../Proofs/HarmonicMeasure/BernoulliWeights.lean)

The finite Riesz measure of a positive functional on continuous functions vanishing at infinity uses the Riesz–Markov–Kakutani theorem in Mathlib, formalised by Yoh Tanimoto and Oliver Butterley. The compact-cutoff mass argument adapts Armstrong's `MarkovProcess/Kernel/PositiveC0OperatorMass.lean` to a bounded positive functional with an arbitrary finite bound. [Flux and the Riesz measure](../Proofs/FluxRieszMeasure.lean)

The Hausdorff dimension arguments use Yury Kudryashov's work on Hausdorff measure and covering in Mathlib. The heat-tail gradient uses parametric integration results by Patrick Massot and gamma integral results by Xavier Roblot and contributors. The numerical estimates use LeanCert's proved rational enclosures for the logarithm. [Dimension of a measure](../Proofs/HarmonicMeasure/MeasureDimension.lean) · [Heat-tail gradient](../Proofs/HeatTailGradientFormula.lean) · [Radial integral](../Proofs/HeatGradientRadial.lean) · [Numerical verification](verification.md)

The selected library sources are compiled with the toolchain fixed by this repository. Where necessary, imports, declaration visibility and proof elaboration were adapted for this version of Lean and Mathlib.
