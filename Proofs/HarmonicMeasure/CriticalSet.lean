module

public import HarmonicMeasure.Maximum.MaximumLipschitz
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Rademacher

@[expose] public section


/-! Zero-level derivatives and the actual critical set of a smooth strictly
subharmonic function. The null assertion is derived from Rademacher applied
to the locally Lipschitz norm of the actual gradient. No critical-null
premise, analytic zero-set result, or unproved geometric axiom is used. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set Asymptotics
open HarmonicMeasure.Reduction
open scoped Topology ContDiff InnerProductSpace

namespace HarmonicMeasure.Contact

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem hasFDerivAt_zero_of_norm_zero {f : E → F} {x : E} (hfx : f x=0)
    (hn : HasFDerivAt (fun y => ‖f y‖) (0 : E →L[ℝ] ℝ) x) :
    HasFDerivAt f (0 : E →L[ℝ] F) x := by
  rw [hasFDerivAt_iff_isLittleO] at hn ⊢
  simp only [hfx,norm_zero,ContinuousLinearMap.zero_apply,sub_zero] at hn ⊢
  exact hn.of_norm_left

theorem fderiv_zero_of_differentiable_norm_at_zero {f : E → F} {x : E}
    (hfx : f x=0) (hn : DifferentiableAt ℝ (fun y => ‖f y‖) x) :
    fderiv ℝ f x=0 := by
  have hmin : IsLocalMin (fun y => ‖f y‖) x := by
    apply Eventually.of_forall
    intro y
    simpa only [hfx,norm_zero] using norm_nonneg (f y)
  have heq : fderiv ℝ (fun y => ‖f y‖) x=0 := hmin.hasFDerivAt_eq_zero hn.hasFDerivAt
  have hn0 : HasFDerivAt (fun y => ‖f y‖) (0 : E →L[ℝ] ℝ) x := by
    simpa only [heq] using hn.hasFDerivAt
  exact (hasFDerivAt_zero_of_norm_zero hfx hn0).fderiv

/-- The derivative of an actual C1 map vanishes almost everywhere on its
actual zero set. The norm is locally Lipschitz even at the zero set. -/
theorem ae_fderiv_zero_on_zero_set [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (μ : Measure E) [IsAddHaarMeasure μ] {f : E → F} (hf : ContDiff ℝ 1 f) :
    ∀ᵐ x ∂μ, f x=0 → fderiv ℝ f x=0 := by
  have hlocal (n : ℕ) : ∀ᵐ x ∂μ,
      x∈Metric.ball (0 : E) ((n : ℝ)+1) → DifferentiableAt ℝ (fun y => ‖f y‖) x := by
    have hc : Continuous (fun x : E => ‖fderiv ℝ f x‖) :=
      (hf.continuous_fderiv (by simp)).norm
    obtain ⟨z,hz,hmax⟩ := (isCompact_closedBall (0 : E) ((n : ℝ)+1)).exists_isMaxOn
      ⟨0,Metric.mem_closedBall_self (by positivity)⟩ hc.continuousOn
    let K : NNReal := ⟨‖fderiv ℝ f z‖,norm_nonneg _⟩
    have hK : LipschitzOnWith K (fun x => ‖f x‖) (Metric.closedBall (0 : E) ((n : ℝ)+1)) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro a ha b hb
      rw [Real.dist_eq,dist_eq_norm]
      change |‖f a‖-‖f b‖|≤‖fderiv ℝ f z‖*‖a-b‖
      have hmvt := (convex_closedBall (0 : E) ((n : ℝ)+1)).norm_image_sub_le_of_norm_fderiv_le
        (fun y _ => hf.differentiable (by simp) y) (fun y hy => hmax hy) hb ha
      exact (abs_norm_sub_norm_le _ _).trans hmvt
    filter_upwards [hK.ae_differentiableWithinAt_of_mem (μ := μ)] with x hx hxB
    exact (hx (Metric.ball_subset_closedBall hxB)).differentiableAt
      (mem_of_superset (Metric.isOpen_ball.mem_nhds hxB) Metric.ball_subset_closedBall)
  have hnorm : ∀ᵐ x ∂μ, DifferentiableAt ℝ (fun y => ‖f y‖) x := by
    filter_upwards [ae_all_iff.mpr hlocal] with x hx
    obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
    apply hx n
    simp only [Metric.mem_ball,dist_zero_right]
    linarith
  filter_upwards [hnorm] with x hx hfx
  exact fderiv_zero_of_differentiable_norm_at_zero hfx hx

theorem gradient_ne_zero_ae_of_positive_trace (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (htrace : ∀ x, 0<hessianTrace v x) :
    ∀ᵐ x : Ambient d ∂volume, gradient v x≠0 := by
  have hG : ContDiff ℝ 1 (gradient v) := (smooth_gradient d v hv).of_le (by simp)
  have hzero := ae_fderiv_zero_on_zero_set (volume : Measure (Ambient d)) hG
  filter_upwards [hzero] with x hx
  intro hg
  have hH : rawHessian v x=0 := hx hg
  simpa [hessianTrace,hH] using htrace x

theorem criticalSet_null_of_positive_trace (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (htrace : ∀ x, 0<hessianTrace v x) :
    volume {x : Ambient d | gradient v x=0}=0 := by
  have hae := gradient_ne_zero_ae_of_positive_trace d v hv htrace
  simpa only [ae_iff,not_not] using hae


end HarmonicMeasure.Contact
