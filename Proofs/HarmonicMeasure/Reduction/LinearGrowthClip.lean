module

public import HarmonicMeasure.Reduction.WeightedTail

@[expose] public section


noncomputable section
open MeasureTheory Set
open scoped BoundedContinuousFunction

namespace HarmonicMeasure.Reduction

def clip (R x : ℝ) : ℝ := max (-R) (min R x)

theorem clip_continuous (R : ℝ) : Continuous (clip R) :=
  continuous_const.max (continuous_const.min continuous_id)

theorem abs_clip_le_radius (R x : ℝ) (hR : 0 ≤ R) : |clip R x| ≤ R := by
  apply abs_le.mpr
  refine ⟨le_max_left _ _, ?_⟩
  exact max_le (by linarith) (min_le_left _ _)

theorem clip_eq_self {R x : ℝ} (hx : |x| ≤ R) : clip R x = x := by
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  rw [clip, min_eq_right hu, max_eq_right hl]

theorem abs_clip_le_abs (R x : ℝ) (hR : 0 ≤ R) : |clip R x| ≤ |x| := by
  by_cases hx : |x| ≤ R
  · rw [clip_eq_self hx]
  · exact (abs_clip_le_radius R x hR).trans (le_of_not_ge hx)

theorem integrable_of_linearGrowth (ν : ProbabilityMeasure ℝ)
    (hi : Integrable (fun x : ℝ => x) (ν : Measure ℝ))
    (B : ℝ → ℝ) (hB : Continuous B) (C : ℝ)
    (hbound : ∀ x, |B x| ≤ C * (1 + |x|)) :
    Integrable B (ν : Measure ℝ) := by
  have hia : Integrable (fun x : ℝ => |x|) (ν : Measure ℝ) := by
    simpa only [Real.norm_eq_abs] using hi.norm
  have hdom : Integrable (fun x : ℝ => C * (1 + |x|)) (ν : Measure ℝ) :=
    ((integrable_const (1 : ℝ)).add hia).const_mul C
  apply hdom.mono' hB.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun x => by
    simpa only [Real.norm_eq_abs] using hbound x)

theorem clipped_growth (B : ℝ → ℝ) (C R : ℝ) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hbound : ∀ x, |B x| ≤ C * (1 + |x|)) (x : ℝ) :
    |B (clip R x)| ≤ C * (1 + |x|) :=
  (hbound _).trans (mul_le_mul_of_nonneg_left
    (by linarith [abs_clip_le_abs R x hR]) hC)

def clippedTest (B : ℝ → ℝ) (hB : Continuous B) (C R : ℝ)
    (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hbound : ∀ x, |B x| ≤ C * (1 + |x|)) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => B (clip R x), hB.comp (clip_continuous R)⟩ (2 * C * (1 + R)) (by
      intro x y
      have hx : |B (clip R x)| ≤ C * (1 + R) :=
        (hbound _).trans (mul_le_mul_of_nonneg_left
          (by linarith [abs_clip_le_radius R x hR]) hC)
      have hy : |B (clip R y)| ≤ C * (1 + R) :=
        (hbound _).trans (mul_le_mul_of_nonneg_left
          (by linarith [abs_clip_le_radius R y hR]) hC)
      change dist (B (clip R x)) (B (clip R y)) ≤ 2 * C * (1 + R)
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans (by linarith))

theorem clip_error_bound (B : ℝ → ℝ) (C R : ℝ) (hC : 0 ≤ C) (hR : 1 ≤ R)
    (hbound : ∀ x, |B x| ≤ C * (1 + |x|)) (x : ℝ) :
    |B x - B (clip R x)| ≤
      4 * C * {x : ℝ | R < |x|}.indicator (fun x => |x|) x := by
  by_cases hx : |x| ≤ R
  · rw [clip_eq_self hx, sub_self, abs_zero,
      Set.indicator_of_notMem (show x ∉ {y : ℝ | R < |y|} from not_lt.mpr hx)]
    simp
  · have htail : R < |x| := lt_of_not_ge hx
    rw [Set.indicator_of_mem (show x ∈ {y : ℝ | R < |y|} from htail)]
    have hclip := abs_clip_le_radius R x (by linarith)
    have h1 := hbound x
    have h2 := hbound (clip R x)
    have hC1 : C ≤ C * |x| := by nlinarith
    have hC2 : C * |clip R x| ≤ C * |x| :=
      mul_le_mul_of_nonneg_left (hclip.trans htail.le) hC
    calc
      |B x - B (clip R x)| ≤ |B x| + |B (clip R x)| := abs_sub _ _
      _ ≤ 4 * C * |x| := by nlinarith

theorem integral_clip_error_le (ν : ProbabilityMeasure ℝ)
    (hi : Integrable (fun x : ℝ => x) (ν : Measure ℝ))
    (B : ℝ → ℝ) (hB : Continuous B) (C R : ℝ) (hC : 0 ≤ C) (hR : 1 ≤ R)
    (hbound : ∀ x, |B x| ≤ C * (1 + |x|)) :
    |(∫ x, B x ∂(ν : Measure ℝ)) - ∫ x, B (clip R x) ∂(ν : Measure ℝ)| ≤
      4 * C * tailMoment (ν : Measure ℝ) R := by
  have hBi := integrable_of_linearGrowth ν hi B hB C hbound
  have hBCi := integrable_of_linearGrowth ν hi (fun x => B (clip R x))
    (hB.comp (clip_continuous R)) C
    (clipped_growth B C R hC (by linarith) hbound)
  have hia : Integrable (fun x : ℝ => |x|) (ν : Measure ℝ) := by
    simpa only [Real.norm_eq_abs] using hi.norm
  have hS : MeasurableSet {x : ℝ | R < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  rw [← integral_sub hBi hBCi]
  calc
    |∫ x, B x - B (clip R x) ∂(ν : Measure ℝ)| ≤
        ∫ x, |B x - B (clip R x)| ∂(ν : Measure ℝ) := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun x => B x - B (clip R x))
    _ ≤ ∫ x, 4 * C * {x : ℝ | R < |x|}.indicator (fun x => |x|) x ∂(ν : Measure ℝ) := by
      apply integral_mono
        (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hBi.sub hBCi).norm)
        ((hia.indicator hS).const_mul (4 * C))
      exact clip_error_bound B C R hC hR hbound
    _ = 4 * C * tailMoment (ν : Measure ℝ) R := by
      rw [integral_const_mul, integral_indicator hS]
      rfl

end HarmonicMeasure.Reduction

