module

public import HarmonicMeasure.ErgodicCompanion
public import HarmonicMeasure.PrefixTailDigits
public import HarmonicMeasure.CodingMeasureDomination
public import HarmonicMeasure.SelfSimilarPaperDimension

@[expose] public section


/-!
# Physical exact dimensionality derived from the manuscript prefix comparison

The original coding law is arbitrary. Its ergodic companion, global bounded
mutual densities, one-step digit bounds, entropy/Lyapunov limits, physical ball
limits and literal base-two dimension estimate are all constructed/proved.
Only the source's prefix-comparison property is an explicit input. No
invariant law, entropy limit, dimension bound or measure comparison is assumed.
-/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.SelfSimilar.SimilaritySystem
open FractalGeometry HarmonicMeasure.Symbolic
variable {I X : Type*} [Fintype I] [MetricSpace X] [Nontrivial X] [CompleteSpace X]
variable [TopologicalSpace I] [DiscreteTopology I] [MeasurableSpace I] [BorelSpace I]
variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable (S : SimilaritySystem I X)

/-- The full exact-dimensionality mechanism of manuscript lines778--788,
with the actual finite original digit masses and actual physical measure. -/
theorem exists_exact_dimension_of_prefix_comparison
    (rho : Measure (ℕ → I)) [IsProbabilityMeasure rho] {ε : ℝ}
    (hε : 0≤ε) (hε1 : ε<1) (hpc : PrefixComparison rho (1-ε) (1+ε)) :
    ∃ s : NNReal,HarmonicMeasure.IsExactDimensional (S.codedMeasure rho) s ∧
      HarmonicMeasure.upperHausdorffDim (S.codedMeasure rho)=(s : ℝ≥0∞) ∧
      ((1-ε)*HarmonicMeasure.SelfSimilar.entropyTwo (digitWeights rho)-Real.log (1+ε)/Real.log 2) /
        ((1+ε)*HarmonicMeasure.SelfSimilar.meanLogContractionTwo (digitWeights rho)
          (fun i => (Dilation.ratio (S.maps i) : ℝ)))≤(s : ℝ) := by
  have ha : 0<1-ε := by linarith
  have hb : 0<1+ε := by linarith
  obtain ⟨ν,hErg,hLo,hHi,hTail,hCluster⟩ := hpc.exists_ergodic_companion ha hb
  obtain ⟨hCodeHi,hCodeInv⟩ := S.codedMeasure_mutual_domination_of_comparison
    rho (ν : Measure (ℕ → I)) ha hLo hHi
  obtain ⟨s,hs,hExact,hDim⟩ := S.exists_dimension_of_mutual_ergodic_domination
    hErg (S.codedMeasure rho) hb (inv_pos.mpr ha) hCodeHi hCodeInv
  have hStep := hTail.one_step_bounds ha.le hb.le
  have hPaper := S.paper_dimension_lower_of_mutual_ergodic_domination hErg
    (digitWeights rho) hε (digitWeights_nonnegative rho) (digitWeights_sum rho)
    (fun x n => (hStep x n).1) (fun x n => (hStep x n).2)
    (S.codedMeasure rho) hb (inv_pos.mpr ha) hCodeHi hCodeInv
  refine ⟨s,hExact,hDim,?_⟩
  simpa only [hDim,ENNReal.coe_toReal] using hPaper

end HarmonicMeasure.SelfSimilar.SimilaritySystem
