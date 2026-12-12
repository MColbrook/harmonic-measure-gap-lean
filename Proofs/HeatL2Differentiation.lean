module

public import GaussianWeakGradient

@[expose] public section


/-! Actual Gaussian differentiation of an L2 datum. The parametric-integral
argument is adapted from this project's checked `HeatBoundedDifferentiation`:
the actual doubled-time Gaussian dominator is multiplied by the datum norm,
and genuine L2 Hölder integrability replaces a bounded-datum premise. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ContDiff ENNReal

namespace HarmonicMeasure.Heat

theorem kernel_gradient_reflected_memLp_two (d : ℕ) {t : ℝ} (ht : 0 < t)
    (x : Ambient d) : MemLp (fun y => gradient (kernel d t) (x - y)) 2 volume := by
  let C : ℝ := (Real.sqrt (16 * t) / (2 * t)) * (2 : ℝ) ^ ((d : ℝ) / 2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hc : Continuous (fun y : Ambient d => gradient (kernel d t) (x - y)) :=
    (BMCompactCapacityV2.continuous_gradient_of_contDiff (kernel_contDiff d t)).comp
      (continuous_const.sub continuous_id)
  have hb (y : Ambient d) : ‖gradient (kernel d t) (x - y)‖ ≤
      C * (4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2) := by
    have h := kernel_gradient_shift_le_double d ht (x - y) 0
    simp only [add_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero,
      zero_div, Real.exp_zero, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left (kernel_le_prefactor d (by positivity) _) hC)
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  apply ((integrable_kernel_gradient_norm_reflected d ht x).const_mul
    (C * (4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2))).mono'
    (hc.norm.pow 2).aestronglyMeasurable
  exact ae_of_all _ fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), pow_two]
    exact mul_le_mul_of_nonneg_right (hb y) (norm_nonneg _)

theorem realHeat_integrable_memLp_two (d : ℕ) {t : ℝ} (ht : 0 < t)
    {F : Ambient d → ℝ} (hF : MemLp F 2 volume) (x : Ambient d) :
    Integrable (fun y => kernel d t (x - y) * F y) :=
  memLp_one_iff_integrable.mp
    (((kernel_memLp_two d ht).comp_measurePreserving (volume.measurePreserving_sub_left x)).mul hF)

theorem realHeat_derivative_integrable_memLp_two (d : ℕ) {t : ℝ} (ht : 0 < t)
    {F : Ambient d → ℝ} (hF : MemLp F 2 volume) (x : Ambient d) :
    Integrable (fun y => F y • fderiv ℝ (kernel d t) (x - y)) := by
  let C : ℝ := (Real.sqrt (16 * t) / (2 * t)) * (2 : ℝ) ^ ((d : ℝ) / 2)
  have hρ : MemLp (fun y => kernel d (2 * t) (x - y)) 2 volume :=
    (kernel_memLp_two d (by positivity)).comp_measurePreserving (volume.measurePreserving_sub_left x)
  have hprod : Integrable (fun y => ‖F y‖ * kernel d (2 * t) (x - y)) :=
    memLp_one_iff_integrable.mp (hF.norm.mul hρ)
  have hm : AEStronglyMeasurable (fun y => F y • fderiv ℝ (kernel d t) (x - y)) volume :=
    hF.aestronglyMeasurable.smul (((kernel_contDiff d t).continuous_fderiv (by simp)).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  apply (hprod.const_mul C).mono' hm
  exact ae_of_all _ fun y => by
    change ‖F y • fderiv ℝ (kernel d t) (x - y)‖ ≤ C * (‖F y‖ * kernel d (2 * t) (x - y))
    rw [norm_smul, kernel_fderiv_norm]
    have h := kernel_gradient_shift_le_double d ht (x - y) 0
    simp only [add_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero,
      zero_div, Real.exp_zero, mul_one] at h
    exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by ring)

theorem realHeat_hasFDerivAt_memLp_two (d : ℕ) {t : ℝ} (ht : 0 < t)
    {F : Ambient d → ℝ} (hF : MemLp F 2 volume) (x₀ : Ambient d) :
    HasFDerivAt (realHeat d t F)
      (∫ y, F y • fderiv ℝ (kernel d t) (x₀ - y)) x₀ := by
  let D : Ambient d → Ambient d → Ambient d →L[ℝ] ℝ :=
    fun x y => F y • fderiv ℝ (kernel d t) (x - y)
  let C : ℝ := (Real.sqrt (16 * t) / (2 * t)) * (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (3 / (8 * t))
  have hρ : MemLp (fun y => kernel d (2 * t) (x₀ - y)) 2 volume :=
    (kernel_memLp_two d (by positivity)).comp_measurePreserving (volume.measurePreserving_sub_left x₀)
  have hDom : Integrable (fun y => C * (‖F y‖ * kernel d (2 * t) (x₀ - y))) :=
    (memLp_one_iff_integrable.mp (hF.norm.mul hρ)).const_mul C
  have hdiff (y x : Ambient d) : HasFDerivAt (fun z => kernel d t (z - y) * F y) (D x y) x := by
    have hk : HasFDerivAt (fun z => kernel d t (z - y)) (fderiv ℝ (kernel d t) (x - y)) x := by
      have h := ((kernel_contDiff d t).differentiable (by simp) (x - y)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const y)
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id, id_eq] using h
    exact (hk.const_smul (F y)).congr_of_eventuallyEq
      (Eventually.of_forall fun z => by change kernel d t (z - y) * F y = F y * kernel d t (z - y); ring)
  have hbound : ∀ᵐ y ∂volume, ∀ x ∈ ball x₀ 1,
      ‖D x y‖ ≤ C * (‖F y‖ * kernel d (2 * t) (x₀ - y)) := by
    apply ae_of_all
    intro y x hx
    have hxnorm : ‖x - x₀‖ ≤ 1 :=
      (by simpa only [mem_ball, dist_eq_norm] using hx : ‖x - x₀‖ < 1).le
    have hxq : ‖x - x₀‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (x - x₀)]
    have he : Real.exp (3 * ‖x - x₀‖ ^ 2 / (8 * t)) ≤ Real.exp (3 / (8 * t)) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) (by positivity))
    have h := kernel_gradient_shift_le_double d ht (x₀ - y) (x - x₀)
    have hv : (x₀ - y) + (x - x₀) = x - y := by abel
    rw [hv] at h
    have hg : ‖gradient (kernel d t) (x - y)‖ ≤ C * kernel d (2 * t) (x₀ - y) :=
      h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left he (by positivity)) (kernel_pos d (by positivity) _).le)
    change ‖F y • fderiv ℝ (kernel d t) (x - y)‖ ≤ C * (‖F y‖ * kernel d (2 * t) (x₀ - y))
    rw [norm_smul, kernel_fderiv_norm]
    exact (mul_le_mul_of_nonneg_left hg (norm_nonneg _)).trans_eq (by ring)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x₀ zero_lt_one)
    (Eventually.of_forall fun x => (realHeat_integrable_memLp_two d ht hF x).aestronglyMeasurable)
    (realHeat_integrable_memLp_two d ht hF x₀)
    (realHeat_derivative_integrable_memLp_two d ht hF x₀).aestronglyMeasurable hbound hDom
    (ae_of_all _ fun y x _ => hdiff y x)


end HarmonicMeasure.Heat
