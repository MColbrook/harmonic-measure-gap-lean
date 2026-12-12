module

public import HarmonicMeasure.Reduction.WeightedTail
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section


/-!
Varying probability measures, narrow convergence and first-moment tails.
The integrability of the limit is proved, rather than relying on Bochner's
default value for a nonintegrable function.  This layer is independent of
PDE, self-similarity and contact geometry.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace HarmonicMeasure.Reduction

def FirstMomentTailUI (ν : ℕ → ProbabilityMeasure ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 1 ≤ R ∧
    ∀ᶠ n in atTop, tailMoment (ν n : Measure ℝ) R ≤ ε

theorem firstMoment_le_radius_add_tail (ν : ProbabilityMeasure ℝ)
    (hi : Integrable (fun x : ℝ => x) (ν : Measure ℝ))
    (R : ℝ) (hR : 0 ≤ R) :
    ∫ x, |x| ∂(ν : Measure ℝ) ≤ R + tailMoment (ν : Measure ℝ) R := by
  have hS : MeasurableSet {x : ℝ | R < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hia : Integrable (fun x : ℝ => |x|) (ν : Measure ℝ) := by
    simpa only [Real.norm_eq_abs] using hi.norm
  calc
    ∫ x, |x| ∂(ν : Measure ℝ) ≤
        ∫ x, R + {x : ℝ | R < |x|}.indicator (fun x => |x|) x ∂(ν : Measure ℝ) := by
      apply integral_mono hia ((integrable_const R).add (hia.indicator hS))
      intro x
      change |x| ≤ R + (if R < |x| then |x| else 0)
      by_cases hx : R < |x|
      · rw [if_pos hx]
        linarith
      · rw [if_neg hx, add_zero]
        exact le_of_not_gt hx
    _ = R + tailMoment (ν : Measure ℝ) R := by
      rw [integral_add (integrable_const R) (hia.indicator hS), integral_indicator hS]
      simp [tailMoment]

theorem FirstMomentTailUI.eventually_bounded_firstMoment
    (ν : ℕ → ProbabilityMeasure ℝ)
    (hi : ∀ n, Integrable (fun x : ℝ => x) (ν n : Measure ℝ))
    (hUI : FirstMomentTailUI ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      ∫ x, |x| ∂(ν n : Measure ℝ) ≤ C := by
  obtain ⟨R, hR, htail⟩ := hUI 1 zero_lt_one
  refine ⟨R + 1, by linarith, ?_⟩
  filter_upwards [htail] with n hn
  have h := firstMoment_le_radius_add_tail (ν n) (hi n) R (by linarith)
  linarith

theorem weak_lintegral_le_bound (νs : ℕ → ProbabilityMeasure ℝ)
    (ν : ProbabilityMeasure ℝ) (hweak : Tendsto νs atTop (𝓝 ν))
    (F : ℝ → ℝ) (hF : Continuous F) (hF0 : ∀ x, 0 ≤ F x)
    (hi : ∀ n, Integrable F (νs n : Measure ℝ)) (C : ℝ)
    (hbound : ∀ᶠ n in atTop, ∫ x, F x ∂(νs n : Measure ℝ) ≤ C) :
    ∫⁻ x, ENNReal.ofReal (F x) ∂(ν : Measure ℝ) ≤ ENNReal.ofReal C := by
  have hl := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    hF hF0 (fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hweak hG)
  apply hl.trans
  refine Filter.liminf_le_of_frequently_le ?_
    ⟨0, Filter.Eventually.of_forall (fun _ => bot_le)⟩
  apply (hbound.mono ?_).frequently
  intro n hn
  rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ hF0)]
  exact ENNReal.ofReal_le_ofReal hn

theorem FirstMomentTailUI.integrable_limit (νs : ℕ → ProbabilityMeasure ℝ)
    (ν : ProbabilityMeasure ℝ) (hweak : Tendsto νs atTop (𝓝 ν))
    (hi : ∀ n, Integrable (fun x : ℝ => x) (νs n : Measure ℝ))
    (hUI : FirstMomentTailUI νs) :
    Integrable (fun x : ℝ => x) (ν : Measure ℝ) := by
  obtain ⟨C, hC, hbound⟩ := hUI.eventually_bounded_firstMoment νs hi
  have hia : ∀ n, Integrable (fun x : ℝ => |x|) (νs n : Measure ℝ) := by
    intro n
    simpa only [Real.norm_eq_abs] using (hi n).norm
  have hL := weak_lintegral_le_bound νs ν hweak (fun x => |x|)
    continuous_abs abs_nonneg hia C hbound
  refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
  change ∫⁻ x, ‖x‖ₑ ∂(ν : Measure ℝ) < ∞
  simp_rw [Real.enorm_eq_ofReal_abs]
  exact hL.trans_lt ENNReal.ofReal_lt_top

end HarmonicMeasure.Reduction

