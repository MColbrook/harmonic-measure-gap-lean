module

public import HarmonicMeasure.CodingCompanionDimension

@[expose] public section


/-!
# The actual spatial probability and its literal first-generation masses

The symbolic distribution is the proved comap of the genuine coding embedding.
It is not supplied as an abstract probability. The resulting exact dimension
and paper quotient refer to the original spatial measure, carried by the
actual compact attractor, and its actual first-generation image masses.
The potential-theoretic prefix comparison remains an explicit input.
-/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.SelfSimilar.SimilaritySystem
open HarmonicMeasure.Symbolic
variable {I X : Type*} [Fintype I] [MetricSpace X] [Nontrivial X] [CompleteSpace X]
variable [TopologicalSpace I] [DiscreteTopology I] [MeasurableSpace I] [BorelSpace I]
variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable (S : SimilaritySystem I X)

theorem attractorCylinder_singleton (i : I) :
    S.attractorCylinder [i]=(S.maps i) '' S.attractor := by
  simp only [attractorCylinder,wordMap,Dilation.coe_comp,Dilation.coe_id,Function.id_comp]

theorem digitWeights_symbolic_eq_piece (μ : Measure X) (hfull : μ S.attractorᶜ=0) (i : I) :
    digitWeights (S.symbolicMeasure μ) i=(μ ((S.maps i) '' S.attractor)).toReal := by
  have h := S.symbolicMeasure_prefix μ hfull [i]
  have hSet : {x : ℕ → I | PiNat.res x [i].length=[i]}={x : ℕ → I | x 0=i} := by
    ext x
    simp [PiNat.res_succ,PiNat.res_zero]
  rw [hSet,S.attractorCylinder_singleton] at h
  exact congrArg ENNReal.toReal h

/-- The spatial exact-dimension result at manuscript lines778--788 for an
actual attractor-carried probability and its literal first-generation masses.
The actual ergodic companion and density comparisons are derived internally. -/
theorem exists_spatial_exact_dimension_of_prefix_comparison
    (μ : Measure X) [IsProbabilityMeasure μ] (hfull : μ S.attractorᶜ=0) {ε : ℝ}
    (hε : 0≤ε) (hε1 : ε<1)
    (hpc : PrefixComparison (S.symbolicMeasure μ) (1-ε) (1+ε)) :
    ∃ s : NNReal,HarmonicMeasure.IsExactDimensional μ s ∧
      HarmonicMeasure.upperHausdorffDim μ=(s : ℝ≥0∞) ∧
      ((1-ε)*HarmonicMeasure.SelfSimilar.entropyTwo
          (fun i => (μ ((S.maps i) '' S.attractor)).toReal)-Real.log (1+ε)/Real.log 2) /
        ((1+ε)*HarmonicMeasure.SelfSimilar.meanLogContractionTwo
          (fun i => (μ ((S.maps i) '' S.attractor)).toReal)
          (fun i => (Dilation.ratio (S.maps i) : ℝ)))≤(s : ℝ) := by
  letI : IsProbabilityMeasure (S.symbolicMeasure μ) := S.symbolicMeasure_isProbability μ hfull
  obtain ⟨s,hExact,hDim,hLower⟩ := S.exists_exact_dimension_of_prefix_comparison
    (S.symbolicMeasure μ) hε hε1 hpc
  rw [S.codedMeasure_symbolicMeasure μ hfull] at hExact hDim
  have hp : digitWeights (S.symbolicMeasure μ)=(fun i => (μ ((S.maps i) '' S.attractor)).toReal) :=
    funext (S.digitWeights_symbolic_eq_piece μ hfull)
  rw [hp] at hLower
  exact ⟨s,hExact,hDim,hLower⟩

end HarmonicMeasure.SelfSimilar.SimilaritySystem
