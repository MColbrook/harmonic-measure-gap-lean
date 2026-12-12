module

public import HarmonicMeasure.Reduction.WeakFirstMoment

@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace HarmonicMeasure.Reduction

def excess (R x : ℝ) : ℝ := max (|x| - R) 0

theorem excess_continuous (R : ℝ) : Continuous (excess R) :=
  (continuous_abs.sub continuous_const).max continuous_const

theorem excess_nonnegative (R x : ℝ) : 0 ≤ excess R x := le_max_right _ _

theorem excess_le_abs (R x : ℝ) (hR : 0 ≤ R) : excess R x ≤ |x| := by
  apply max_le
  · linarith
  · exact abs_nonneg _

theorem excess_integrable (ν : ProbabilityMeasure ℝ)
    (hi : Integrable (fun x : ℝ => x) (ν : Measure ℝ))
    (R : ℝ) (hR : 0 ≤ R) : Integrable (excess R) (ν : Measure ℝ) := by
  have hia : Integrable (fun x : ℝ => |x|) (ν : Measure ℝ) := by
    simpa only [Real.norm_eq_abs] using hi.norm
  apply hia.mono' (excess_continuous R).aestronglyMeasurable
  filter_upwards [] with x
  simpa only [Real.norm_eq_abs, abs_of_nonneg (excess_nonnegative R x)]
    using excess_le_abs R x hR

theorem integral_excess_le_tailMoment (ν : ProbabilityMeasure ℝ)
    (hi : Integrable (fun x : ℝ => x) (ν : Measure ℝ))
    (R : ℝ) (hR : 0 ≤ R) :
    ∫ x, excess R x ∂(ν : Measure ℝ) ≤ tailMoment (ν : Measure ℝ) R := by
  have hS : MeasurableSet {x : ℝ | R < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hia : Integrable (fun x : ℝ => |x|) (ν : Measure ℝ) := by
    simpa only [Real.norm_eq_abs] using hi.norm
  rw [tailMoment, ← integral_indicator hS]
  apply integral_mono (excess_integrable ν hi R hR) (hia.indicator hS)
  intro x
  by_cases hx : R < |x|
  · rw [Set.indicator_of_mem (show x ∈ {y : ℝ | R < |y|} from hx)]
    exact excess_le_abs R x hR
  · rw [Set.indicator_of_notMem (show x ∉ {y : ℝ | R < |y|} from hx)]
    exact max_le (sub_nonpos.mpr (le_of_not_gt hx)) le_rfl

theorem tailMoment_two_mul_le_excess (ν : ProbabilityMeasure ℝ)
    (hi : Integrable (fun x : ℝ => x) (ν : Measure ℝ))
    (R : ℝ) (hR : 0 ≤ R) :
    tailMoment (ν : Measure ℝ) (2 * R) ≤
      2 * ∫ x, excess R x ∂(ν : Measure ℝ) := by
  have hS : MeasurableSet {x : ℝ | 2 * R < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hia : Integrable (fun x : ℝ => |x|) (ν : Measure ℝ) := by
    simpa only [Real.norm_eq_abs] using hi.norm
  rw [tailMoment, ← integral_indicator hS, ← integral_const_mul]
  apply integral_mono (hia.indicator hS) ((excess_integrable ν hi R hR).const_mul 2)
  intro x
  by_cases hx : 2 * R < |x|
  · rw [Set.indicator_of_mem (show x ∈ {y : ℝ | 2 * R < |y|} from hx)]
    change |x| ≤ 2 * max (|x| - R) 0
    rw [max_eq_left (by linarith)]
    linarith
  · rw [Set.indicator_of_notMem (show x ∉ {y : ℝ | 2 * R < |y|} from hx)]
    exact mul_nonneg (by norm_num) (excess_nonnegative R x)

theorem tailMoment_antitone (ν : ProbabilityMeasure ℝ)
    (hi : Integrable (fun x : ℝ => x) (ν : Measure ℝ))
    {R S : ℝ} (hRS : R ≤ S) :
    tailMoment (ν : Measure ℝ) S ≤ tailMoment (ν : Measure ℝ) R := by
  have hR : MeasurableSet {x : ℝ | R < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hS : MeasurableSet {x : ℝ | S < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hia : Integrable (fun x : ℝ => |x|) (ν : Measure ℝ) := by
    simpa only [Real.norm_eq_abs] using hi.norm
  rw [tailMoment, tailMoment, ← integral_indicator hS, ← integral_indicator hR]
  apply integral_mono (hia.indicator hS) (hia.indicator hR)
  intro x
  by_cases hx : S < |x|
  · rw [Set.indicator_of_mem (show x ∈ {y : ℝ | S < |y|} from hx),
      Set.indicator_of_mem (show x ∈ {y : ℝ | R < |y|} from hRS.trans_lt hx)]
  · rw [Set.indicator_of_notMem (show x ∉ {y : ℝ | S < |y|} from hx)]
    exact Set.indicator_nonneg (fun x _ => abs_nonneg x) x

theorem weak_integral_excess_le (νs : ℕ → ProbabilityMeasure ℝ)
    (ν : ProbabilityMeasure ℝ) (hweak : Tendsto νs atTop (𝓝 ν))
    (his : ∀ n, Integrable (fun x : ℝ => x) (νs n : Measure ℝ))
    (hi : Integrable (fun x : ℝ => x) (ν : Measure ℝ))
    (R ε : ℝ) (hR : 0 ≤ R) (hε : 0 ≤ ε)
    (htail : ∀ᶠ n in atTop, tailMoment (νs n : Measure ℝ) R ≤ ε) :
    ∫ x, excess R x ∂(ν : Measure ℝ) ≤ ε := by
  have hbound : ∀ᶠ n in atTop, ∫ x, excess R x ∂(νs n : Measure ℝ) ≤ ε := by
    filter_upwards [htail] with n hn
    exact (integral_excess_le_tailMoment (νs n) (his n) R hR).trans hn
  have hL := weak_lintegral_le_bound νs ν hweak (excess R)
    (excess_continuous R) (excess_nonnegative R)
    (fun n => excess_integrable (νs n) (his n) R hR) ε hbound
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hL
  rw [← ofReal_integral_eq_lintegral_ofReal (excess_integrable ν hi R hR)
    (ae_of_all _ (excess_nonnegative R))] at hto
  simpa only [ENNReal.toReal_ofReal (integral_nonneg (excess_nonnegative R)),
    ENNReal.toReal_ofReal hε] using hto

theorem FirstMomentTailUI.common_tail_radius (νs : ℕ → ProbabilityMeasure ℝ)
    (ν : ProbabilityMeasure ℝ) (hweak : Tendsto νs atTop (𝓝 ν))
    (his : ∀ n, Integrable (fun x : ℝ => x) (νs n : Measure ℝ))
    (hUI : FirstMomentTailUI νs) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ tailMoment (ν : Measure ℝ) R ≤ 2 * ε ∧
      ∀ᶠ n in atTop, tailMoment (νs n : Measure ℝ) R ≤ ε := by
  obtain ⟨R, hR, htail⟩ := hUI ε hε
  have hi := hUI.integrable_limit νs ν hweak his
  have hexc := weak_integral_excess_le νs ν hweak his hi R ε (by linarith) hε.le htail
  refine ⟨2 * R, by linarith, ?_, ?_⟩
  · exact (tailMoment_two_mul_le_excess ν hi R (by linarith)).trans
      (mul_le_mul_of_nonneg_left hexc (by norm_num))
  · filter_upwards [htail] with n hn
    exact (tailMoment_antitone (νs n) (his n) (by linarith : R ≤ 2 * R)).trans hn

end HarmonicMeasure.Reduction

