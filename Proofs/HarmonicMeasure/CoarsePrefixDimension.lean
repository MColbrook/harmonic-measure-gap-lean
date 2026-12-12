module

public import HarmonicMeasure.SpatialPrefixComparison
public import HarmonicMeasure.ErgodicCompanion
public import HarmonicMeasure.CodingMeasureDomination
public import HarmonicMeasure.SelfSimilarDensityDimension

@[expose] public section


/-! Coarse positive two-sided spatial prefix constants suffice for actual
Euclidean exact dimensionality. The sharper near-one entropy quotient is
separate. This wrapper reuses the already reviewed genuine Cesaro/ergodic,
SMB/Birkhoff and physical measure-transport proofs of this project. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.SelfSimilar.SimilaritySystem
open HarmonicMeasure.Symbolic
variable {I X : Type*} [Fintype I] [MetricSpace X] [Nontrivial X] [CompleteSpace X]
  [TopologicalSpace I] [DiscreteTopology I] [MeasurableSpace I] [BorelSpace I]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

theorem exists_spatial_exact_dimension_of_coarse_prefix_comparison
    (S : SimilaritySystem I X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hfull : μ S.attractorᶜ=0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hpc : S.SpatialPrefixComparison μ a b) :
    ∃ s : NNReal,HarmonicMeasure.IsExactDimensional μ s ∧
      HarmonicMeasure.upperHausdorffDim μ=(s : ℝ≥0∞) := by
  letI : IsProbabilityMeasure (S.symbolicMeasure μ) := S.symbolicMeasure_isProbability μ hfull
  obtain ⟨ν,hErg,hLo,hHi,_hTail,_hCluster⟩ :=
    (SpatialPrefixComparison.to_symbolic S hfull hpc).exists_ergodic_companion ha hb
  obtain ⟨hCodeHi,hCodeInv⟩ := S.codedMeasure_mutual_domination_of_comparison
    (S.symbolicMeasure μ) (ν : Measure (ℕ → I)) ha hLo hHi
  rw [S.codedMeasure_symbolicMeasure μ hfull] at hCodeHi hCodeInv
  obtain ⟨s,_hs,hExact,hDim⟩ := S.exists_dimension_of_mutual_ergodic_domination
    hErg μ hb (inv_pos.mpr ha) hCodeHi hCodeInv
  exact ⟨s,hExact,hDim⟩

end HarmonicMeasure.SelfSimilar.SimilaritySystem
