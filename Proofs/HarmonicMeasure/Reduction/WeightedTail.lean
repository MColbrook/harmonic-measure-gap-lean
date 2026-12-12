module

public import HarmonicMeasure.Reduction.WeightedLaw

@[expose] public section


/-! Tail expectations transported through the actual normalized weighted law. -/
noncomputable section
open MeasureTheory Set

namespace HarmonicMeasure.Reduction

variable {X : Type*} [MeasurableSpace X]

def tailMoment (ν : Measure ℝ) (R : ℝ) : ℝ :=
  ∫ y in {y : ℝ | R < |y|}, |y| ∂ν

theorem tailMoment_weightedLaw (μ : Measure X) (w : X → ℝ) (h : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hm : Measurable w) (hZ : 0 < totalWeight μ w)
    (hh : Measurable h) (R : ℝ) :
    tailMoment (weightedLaw μ w h) R =
      (totalWeight μ w)⁻¹ *
        ∫ x, w x * ({y : ℝ | R < |y|}.indicator (fun y => |y|) (h x)) ∂μ := by
  have hS : MeasurableSet {y : ℝ | R < |y|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  rw [tailMoment, ← integral_indicator hS]
  exact integral_weightedLaw μ w h hw hm hZ hh _ (continuous_abs.measurable.indicator hS)

theorem integrable_weighted_firstMoment (μ : Measure X) (w : X → ℝ) (h : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hm : Measurable w) (hZ : 0 < totalWeight μ w)
    (hh : Measurable h) (hi : Integrable (fun x => w x * |h x|) μ) :
    Integrable (fun y : ℝ => y) (weightedLaw μ w h) := by
  apply (integrable_weightedLaw_iff μ w h hw hm hZ hh _ measurable_id).mpr
  apply (integrable_norm_iff (hm.mul hh).aestronglyMeasurable).mp
  simpa only [Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_of_nonneg (hw _)] using hi

theorem tailMoment_le_badRegion (μ : Measure X) (w : X → ℝ) (h : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hm : Measurable w) (hZ : 0 < totalWeight μ w)
    (hh : Measurable h) (hi : Integrable (fun x => w x * |h x|) μ)
    (A : Set X) (hA : MeasurableSet A) (M R : ℝ) (hMR : M ≤ R)
    (hgood : ∀ x ∈ A, |h x| ≤ M) :
    tailMoment (weightedLaw μ w h) R ≤
      (totalWeight μ w)⁻¹ * ∫ x in Aᶜ, w x * |h x| ∂μ := by
  let S : Set X := {x | R < |h x|}
  have hS : MeasurableSet S :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hh)
  have heq : (fun x => w x * {y : ℝ | R < |y|}.indicator (fun y => |y|) (h x)) =
      S.indicator (fun x => w x * |h x|) := by
    funext x
    by_cases hx : R < |h x|
    · simp [S, hx]
    · simp [S, hx]
  rw [tailMoment_weightedLaw μ w h hw hm hZ hh R, heq, ← integral_indicator hA.compl]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hZ.le)
  apply integral_mono (hi.indicator hS) (hi.indicator hA.compl)
  intro x
  by_cases hx : x ∈ S
  · have hnotA : x ∉ A := by
      intro hxA
      exact (not_lt_of_ge ((hgood x hxA).trans hMR)) hx
    simp [Set.indicator_of_mem, hx, hnotA]
  · rw [Set.indicator_of_notMem hx]
    exact Set.indicator_nonneg (fun x _ => mul_nonneg (hw x) (abs_nonneg _)) x

end HarmonicMeasure.Reduction

