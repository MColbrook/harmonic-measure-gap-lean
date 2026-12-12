module

public import HarmonicMeasureAnalytic.BrownianExitComparison
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Positive Gaussian transitions and nonzero exit laws

Full support is proved from the genuine one-dimensional Gaussian density,
finite product measures and the orthonormal-basis representation of the
standard Gaussian. No positivity property is postulated for Brownian motion.
-/

@[expose] public section

noncomputable section
open Set MeasureTheory ProbabilityTheory MarkovProcess
open scoped ENNReal NNReal

namespace HarmonicMeasure.Analytic

section Gaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem stdGaussian_isOpenPosMeasure : (stdGaussian E).IsOpenPosMeasure := by
  letI : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 (by simp : (1 : ℝ≥0) ≠ 0)).isOpenPosMeasure
  let b := stdOrthonormalBasis ℝ E
  let f : (Fin (Module.finrank ℝ E) → ℝ) → E := fun v => ∑ i, v i • b i
  have hf : Continuous f := by fun_prop
  have hsurj : Function.Surjective f := by
    intro x
    refine ⟨fun i => b.repr x i, ?_⟩
    exact b.sum_repr x
  simpa only [stdGaussian, f, b] using
    (Continuous.isOpenPosMeasure_map
      (μ := Measure.pi (fun _ : Fin (Module.finrank ℝ E) => gaussianReal 0 1)) hf hsurj)

theorem heatMeasure_isOpenPosMeasure (x : E) {t : ℝ≥0} (ht : 0 < t) :
    (MarkovProcess.heatMeasure x t).IsOpenPosMeasure := by
  letI : (stdGaussian E).IsOpenPosMeasure := stdGaussian_isOpenPosMeasure
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  have hs : Real.sqrt (t : ℝ) ≠ 0 := (Real.sqrt_pos.mpr htR).ne'
  let f : E → E := fun z => x + Real.sqrt (t : ℝ) • z
  have hf : Continuous f := by fun_prop
  have hsurj : Function.Surjective f := by
    intro y
    refine ⟨(Real.sqrt (t : ℝ))⁻¹ • (y-x), ?_⟩
    simp [f, smul_smul, hs]
  simpa only [MarkovProcess.heatMeasure, f] using
    (Continuous.isOpenPosMeasure_map (μ := stdGaussian E) hf hsurj)

theorem heatMeasure_pos_of_open (x : E) {t : ℝ≥0} (ht : 0 < t)
    {A : Set E} (hA : IsOpen A) (hne : A.Nonempty) :
    0 < MarkovProcess.heatMeasure x t A := by
  letI : (MarkovProcess.heatMeasure x t).IsOpenPosMeasure := heatMeasure_isOpenPosMeasure x ht
  exact hA.measure_pos _ hne

end Gaussian

/-- A domain with a nonempty open exterior has a genuine nonzero exit law.
No assertion is made for polar complements, where the exit law can vanish. -/
theorem harmonicMeasure_ne_zero_of_exterior {d : ℕ} (U : Set (Euclidean d))
    (hU : IsOpen U) (x : Euclidean d) (hext : (interior Uᶜ).Nonempty) :
    harmonicMeasure U hU x ≠ 0 := by
  apply harmonicMeasure_ne_zero_of_heatMeasure_outside U hU x 1
  exact (heatMeasure_pos_of_open x (by norm_num : (0 : ℝ≥0) < 1)
    isOpen_interior hext).trans_le (measure_mono interior_subset)


end HarmonicMeasure.Analytic
