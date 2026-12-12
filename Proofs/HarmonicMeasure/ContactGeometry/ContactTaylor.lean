module

public import HarmonicMeasure.ContactGeometry.ContactMaximum
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section


/-!
A genuine local quadratic upper estimate, obtained by applying Mathlib's
convex-domain mean-value bound twice: first to the gradient, then to the
linear Taylor remainder. No Taylor-remainder estimate is assumed as a field.
-/
noncomputable section
open MeasureTheory Set Filter
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace

namespace HarmonicMeasure.Contact

def linearRemainder (d : ℕ) (v : Ambient d → ℝ) (x z : Ambient d) : ℝ :=
  v z - v x - inner ℝ (gradient v x) (z - x)

theorem linearRemainder_hasFDerivAt (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (x z : Ambient d) :
    HasFDerivAt (linearRemainder d v x)
      ((InnerProductSpace.toDual ℝ (Ambient d)) (gradient v z - gradient v x)) z := by
  have hL : HasFDerivAt (fun w : Ambient d => inner ℝ (gradient v x) (w - x))
      (innerSL ℝ (gradient v x)) z := by
    have h0 : HasFDerivAt (innerSL ℝ (gradient v x)) (innerSL ℝ (gradient v x)) (z - x) :=
      (innerSL ℝ (gradient v x)).hasFDerivAt
    have h := h0.comp z ((hasFDerivAt_id z).sub_const x)
    convert! h using 1
  have hb := ((hv.differentiable (by simp) z).hasFDerivAt.sub_const (v x)).sub hL
  rw [map_sub, toDual_gradient]
  convert! hb using 1 <;> ext a <;> rfl

theorem linearRemainder_fderiv_norm (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (x z : Ambient d) :
    ‖fderiv ℝ (linearRemainder d v x) z‖ = ‖gradient v z - gradient v x‖ := by
  rw [(linearRemainder_hasFDerivAt d v hv x z).fderiv]
  exact (InnerProductSpace.toDual ℝ (Ambient d)).norm_map _

theorem quadratic_upper_of_hessian_bound (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (x : Ambient d) (M : ℝ) (hM : 0 ≤ M)
    (hH : ∀ w ∈ Metric.closedBall x 1, ‖rawHessian v w‖ ≤ M)
    (z : Ambient d) (hz : ‖z - x‖ ≤ 1) :
    v z ≤ v x + inner ℝ (gradient v x) (z - x) + M * ‖z - x‖ ^ 2 := by
  have hx : x ∈ Metric.closedBall x (1 : ℝ) := Metric.mem_closedBall_self zero_le_one
  have hGrad (w : Ambient d) (hw : w ∈ Metric.closedBall x 1) :
      ‖gradient v w - gradient v x‖ ≤ M * ‖w - x‖ := by
    exact (convex_closedBall x (1 : ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun a _ => (smooth_gradient d v hv).differentiable (by simp) a) hH hx hw
  let D := ‖z - x‖
  have hxD : x ∈ Metric.closedBall x D := Metric.mem_closedBall_self (norm_nonneg _)
  have hzD : z ∈ Metric.closedBall x D := by
    simp only [Metric.mem_closedBall, dist_eq_norm, D, le_refl]
  have hRD : ∀ w ∈ Metric.closedBall x D,
      ‖fderiv ℝ (linearRemainder d v x) w‖ ≤ M * D := by
    intro w hw
    have hwNorm : ‖w - x‖ ≤ D := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hw
    have hwUnit : w ∈ Metric.closedBall x (1 : ℝ) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hwNorm.trans hz
    rw [linearRemainder_fderiv_norm d v hv x w]
    exact (hGrad w hwUnit).trans (mul_le_mul_of_nonneg_left hwNorm hM)
  have hRem := (convex_closedBall x D).norm_image_sub_le_of_norm_fderiv_le
    (fun w _ => (linearRemainder_hasFDerivAt d v hv x w).differentiableAt) hRD hxD hzD
  have hzero : linearRemainder d v x x = 0 := by simp [linearRemainder]
  rw [hzero, sub_zero, Real.norm_eq_abs] at hRem
  have hUpper : linearRemainder d v x z ≤ M * ‖z - x‖ ^ 2 := by
    calc
      _ ≤ |linearRemainder d v x z| := le_abs_self _
      _ ≤ (M * D) * ‖z - x‖ := hRem
      _ = _ := by dsimp [D]; ring
  dsimp [linearRemainder] at hUpper
  linarith

theorem exists_positive_hessian_bound (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (x : Ambient d) :
    ∃ M : ℝ, 0 < M ∧ ∀ w ∈ Metric.closedBall x 1, ‖rawHessian v w‖ ≤ M := by
  obtain ⟨a, ha, hmax⟩ := (isCompact_closedBall x (1 : ℝ)).exists_isMaxOn
    ⟨x, Metric.mem_closedBall_self zero_le_one⟩
    (smooth_rawHessian_continuous d v hv).norm.continuousOn
  refine ⟨‖rawHessian v a‖ + 1, by positivity, ?_⟩
  intro w hw
  exact (hmax hw).trans (by linarith)

end HarmonicMeasure.Contact

