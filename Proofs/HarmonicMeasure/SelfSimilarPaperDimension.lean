module

public import HarmonicMeasure.SelfSimilarDimensionLower

@[expose] public section


/-!
# The literal base-two physical dimension estimate in the manuscript

The change of logarithm base is an equality, including zero reference digit
weights and any total-division edge case. The physical application derives
the actual entropy/Lyapunov bound from actual one-step prefix mass bounds.
-/
noncomputable section
open Filter Set Function MeasureTheory
open scoped NNReal ENNReal Topology
namespace HarmonicMeasure.SelfSimilar.SimilaritySystem
open FractalGeometry HarmonicMeasure.Symbolic
variable {I X : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
variable [MetricSpace X] [Nontrivial X]
variable (S : SimilaritySystem I X)

theorem meanLogContractionTwo_eq_reference (p : I → ℝ) :
    HarmonicMeasure.SelfSimilar.meanLogContractionTwo p
      (fun i => (Dilation.ratio (S.maps i) : ℝ)) = S.referenceLyapunov p/Real.log 2 := by
  unfold HarmonicMeasure.SelfSimilar.meanLogContractionTwo referenceLyapunov
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem quotient_div_same_denominator (a b c : ℝ) (hc : c≠0) :
    (a/c)/(b/c)=a/b := by
  by_cases hb : b=0
  · simp [hb]
  · field_simp [hc,hb]

theorem paperDimensionQuotient_eq_natural (p : I → ℝ) (ε : ℝ) :
    ((1-ε)*HarmonicMeasure.SelfSimilar.entropyTwo p-Real.log (1+ε)/Real.log 2) /
      ((1+ε)*HarmonicMeasure.SelfSimilar.meanLogContractionTwo p
        (fun i => (Dilation.ratio (S.maps i) : ℝ))) =
      ((1-ε)*HarmonicMeasure.SelfSimilar.entropyNatural p-Real.log (1+ε)) /
        ((1+ε)*S.referenceLyapunov p) := by
  rw [S.meanLogContractionTwo_eq_reference]
  unfold HarmonicMeasure.SelfSimilar.entropyTwo
  calc
    _ = (((1-ε)*HarmonicMeasure.SelfSimilar.entropyNatural p-Real.log (1+ε))/Real.log 2) /
        (((1+ε)*S.referenceLyapunov p)/Real.log 2) := by congr 1 <;> ring
    _ = _ := quotient_div_same_denominator _ _ _ (Real.log_pos (by norm_num : (1 : ℝ)<2)).ne'

variable [CompleteSpace X] [TopologicalSpace I] [DiscreteTopology I] [BorelSpace I]
variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- The literal base-two bound at manuscript lines785--788 for the genuine
coded physical measure; no exact-dimension or entropy-rate input is assumed. -/
theorem paper_physical_dimension_lower_of_one_step
    {ν : Measure (ℕ → I)} [IsProbabilityMeasure ν] (hν : Ergodic shiftPlus ν)
    (p : I → ℝ) {ε : ℝ} (hε : 0≤ε) (hp : ∀ i,0≤p i) (hsum : ∑ i,p i=1)
    (hlo : ∀ (x : ℕ → I) (n : ℕ),
      (1-ε)*p (x n)*(ν {y | PiNat.res y n=PiNat.res x n}).toReal≤
        (ν {y | PiNat.res y (n+1)=PiNat.res x (n+1)}).toReal)
    (hhi : ∀ (x : ℕ → I) (n : ℕ),
      (ν {y | PiNat.res y (n+1)=PiNat.res x (n+1)}).toReal≤
        (1+ε)*p (x n)*(ν {y | PiNat.res y n=PiNat.res x n}).toReal) :
    ((1-ε)*HarmonicMeasure.SelfSimilar.entropyTwo p-Real.log (1+ε)/Real.log 2) /
      ((1+ε)*HarmonicMeasure.SelfSimilar.meanLogContractionTwo p
        (fun i => (Dilation.ratio (S.maps i) : ℝ))) ≤
      (HarmonicMeasure.upperHausdorffDim (S.codedMeasure ν)).toReal := by
  rw [S.paperDimensionQuotient_eq_natural]
  exact S.physical_dimension_lower_of_one_step hν p hε hp hsum hlo hhi

/-- The same literal bound for any actual finite physical law satisfying
proved bounded mutual measure domination with the genuine ergodic coding law. -/
theorem paper_dimension_lower_of_mutual_ergodic_domination
    {ν : Measure (ℕ → I)} [IsProbabilityMeasure ν] (hν : Ergodic shiftPlus ν)
    (p : I → ℝ) {ε : ℝ} (hε : 0≤ε) (hp : ∀ i,0≤p i) (hsum : ∑ i,p i=1)
    (hlo : ∀ (x : ℕ → I) (n : ℕ),
      (1-ε)*p (x n)*(ν {y | PiNat.res y n=PiNat.res x n}).toReal≤
        (ν {y | PiNat.res y (n+1)=PiNat.res x (n+1)}).toReal)
    (hhi : ∀ (x : ℕ → I) (n : ℕ),
      (ν {y | PiNat.res y (n+1)=PiNat.res x (n+1)}).toReal≤
        (1+ε)*p (x n)*(ν {y | PiNat.res y n=PiNat.res x n}).toReal)
    (μ : Measure X) [IsFiniteMeasure μ] {C D : ℝ} (hC : 0<C) (hD : 0<D)
    (hcode : S.codedMeasure ν≤ENNReal.ofReal C • μ)
    (hμ : μ≤ENNReal.ofReal D • S.codedMeasure ν) :
    ((1-ε)*HarmonicMeasure.SelfSimilar.entropyTwo p-Real.log (1+ε)/Real.log 2) /
      ((1+ε)*HarmonicMeasure.SelfSimilar.meanLogContractionTwo p
        (fun i => (Dilation.ratio (S.maps i) : ℝ))) ≤
      (HarmonicMeasure.upperHausdorffDim μ).toReal := by
  rw [S.paperDimensionQuotient_eq_natural,
    S.upperHausdorffDim_of_mutual_ergodic_domination hν μ hC hD hcode hμ]
  exact S.entropy_lyapunov_lower_of_one_step hν p hε hp hsum hlo hhi

end HarmonicMeasure.SelfSimilar.SimilaritySystem
