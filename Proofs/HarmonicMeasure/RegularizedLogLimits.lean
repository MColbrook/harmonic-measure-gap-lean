module

public import HarmonicMeasure.RegularizedLogGradient
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section


/-! Removal of the regularization in the actual normal Hessian integral.
The pointwise limit includes the gradient-zero convention, and the proved
operator-norm bound supplies an actual compactly supported integrable majorant. -/

noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.Reduction
open scoped Topology ContDiff InnerProductSpace

namespace HarmonicMeasure.Contact

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem normalSecond_eq_quadratic_div_norm_sq (H : E →L[ℝ] E) (a : E) :
    normalSecond H a=inner ℝ a (H a)/‖a‖^2 := by
  by_cases ha : a=0
  · simp [ha,normalSecond,unitGradient]
  have hn : ‖a‖≠0 := norm_ne_zero_iff.mpr ha
  unfold normalSecond unitGradient
  simp only [map_smul,inner_smul_left,inner_smul_right,starRingEnd_apply,star_trivial]
  field_simp [hn]
  <;> ring

theorem regularizedNormalSecond_tendsto (H : E →L[ℝ] E) (a : E) :
    Tendsto (fun ε : ℝ => regularizedNormalSecond ε H a) (𝓝 0) (𝓝 (normalSecond H a)) := by
  by_cases ha : a=0
  · simp [ha,regularizedNormalSecond,normalSecond,unitGradient]
  have hn : ‖a‖^2≠0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  have hc : ContinuousAt (fun ε : ℝ => inner ℝ a (H a)/(‖a‖^2+ε^2)) 0 :=
    continuousAt_const.div (continuousAt_const.add (continuousAt_id.pow 2)) (by simpa using hn)
  rw [normalSecond_eq_quadratic_div_norm_sq]
  simpa only [regularizedNormalSecond,zero_pow (by norm_num : (2 : ℕ)≠0),add_zero] using hc.tendsto

/-- The actual weighted normal Hessian integral is the limit of the genuine
regularized expressions. No null-critical-set or PDE premise is needed for
this dominated limit, since both conventions vanish at gradient-zero points. -/
theorem integral_regularizedNormalSecond_tendsto (d : ℕ) (v ψ : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ) :
    Integrable (fun x => ψ x*normalSecond (rawHessian v x) (gradient v x)) ∧
      Tendsto (fun ε : ℝ => ∫ x, ψ x*regularizedNormalSecond ε (rawHessian v x) (gradient v x))
        (𝓝[>] 0) (𝓝 (∫ x, ψ x*normalSecond (rawHessian v x) (gradient v x))) := by
  have hg : Continuous (gradient v) := (smooth_gradient d v hv).continuous
  have hH : Continuous (rawHessian v) := smooth_rawHessian_continuous d v hv
  let D : Ambient d → ℝ := fun x => |ψ x| * ‖rawHessian v x‖
  have hD : Integrable D :=
    (hψ.abs.mul hH.norm).integrable_of_hasCompactSupport hcψ.abs.mul_right
  have htarget : Integrable (fun x => ψ x*normalSecond (rawHessian v x) (gradient v x)) := by
    apply hD.mono' (hψ.measurable.mul (smooth_normalSecond_measurable d v hv)).aestronglyMeasurable
    filter_upwards [] with x
    change ‖ψ x*normalSecond (rawHessian v x) (gradient v x)‖ ≤ D x
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (normalSecond_abs_le (rawHessian v x) (gradient v x)) (abs_nonneg _)
  refine ⟨htarget,?_⟩
  refine tendsto_integral_filter_of_dominated_convergence D ?_ ?_ hD ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0<ε)
    have hc : Continuous (fun x => ψ x*regularizedNormalSecond ε (rawHessian v x) (gradient v x)) := by
      unfold regularizedNormalSecond
      exact hψ.mul ((hg.inner (𝕜 := ℝ) (hH.clm_apply hg)).div
        ((hg.norm.pow 2).add continuous_const) (fun x => (regularized_denominator_pos hε _).ne'))
    exact hc.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0<ε)
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_left (regularizedNormalSecond_abs_le hε (rawHessian v x) (gradient v x)) (abs_nonneg _)
  · exact ae_of_all _ fun x =>
      ((regularizedNormalSecond_tendsto (rawHessian v x) (gradient v x)).mono_left nhdsWithin_le_nhds).const_mul (ψ x)


end HarmonicMeasure.Contact
