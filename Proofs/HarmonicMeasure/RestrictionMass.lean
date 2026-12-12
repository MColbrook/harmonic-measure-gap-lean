module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section


/-! The source normalized restriction sigma is exactly Mathlib's cond mu F.
Existing conditional-measure proofs are reused from Rishikesh Vaishnav's
Mathlib ConditionalProbability (Apache2.0) at the pinned revision. These
identities restore the original measure without identifying it with sigma. -/
noncomputable section
open Filter Set Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory
namespace HarmonicMeasure.Approximation
variable {X : Type*} [MeasurableSpace X]

 theorem source_cond_isProbabilityMeasure (μ : Measure X) [IsFiniteMeasure μ]
    (F : Set X) (hFmass : μ F≠0) : IsProbabilityMeasure (ProbabilityTheory.cond μ F) :=
  ProbabilityTheory.cond_isProbabilityMeasure hFmass

 theorem source_cond_full_F (μ : Measure X) (F : Set X) (hF : MeasurableSet F) :
    ProbabilityTheory.cond μ F Fᶜ=0 := by
  rw [ProbabilityTheory.cond_apply hF]
  simp only [inter_compl_self,measure_empty,mul_zero]

 theorem source_smul_cond_eq_restrict (μ : Measure X) [IsFiniteMeasure μ]
    (F : Set X) (hFmass : μ F≠0) :
    (μ F) • ProbabilityTheory.cond μ F=μ.restrict F := by
  rw [ProbabilityTheory.cond,smul_smul,ENNReal.mul_inv_cancel hFmass (measure_ne_top μ F),one_smul]

 theorem original_missing_mass_eq_mul_cond (μ : Measure X) [IsFiniteMeasure μ]
    (F : Set X) (hF : MeasurableSet F) (hFmass : μ F≠0) (A : Set X) :
    μ (F\A)=(μ F)*ProbabilityTheory.cond μ F (F\A) := by
  rw [ProbabilityTheory.cond_apply hF,Set.inter_eq_right.mpr diff_subset,
    ←mul_assoc,ENNReal.mul_inv_cancel hFmass (measure_ne_top μ F),one_mul]

 theorem original_missing_mass_tendsto_zero_of_cond (μ : Measure X) [IsFiniteMeasure μ]
    (F : Set X) (hF : MeasurableSet F) (hFmass : μ F≠0) (A : ℕ → Set X)
    (hmiss : Tendsto (fun n => ProbabilityTheory.cond μ F (F\A n)) atTop (𝓝 0)) :
    Tendsto (fun n => μ (F\A n)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => (μ F)*ProbabilityTheory.cond μ F (F\A n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hmiss (Or.inr (measure_ne_top μ F))
  exact hlim.congr (fun n => (original_missing_mass_eq_mul_cond μ F hF hFmass (A n)).symm)

end HarmonicMeasure.Approximation
