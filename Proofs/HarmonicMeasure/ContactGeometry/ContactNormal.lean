module

public import HarmonicMeasure.ContactGeometry.ContactMaximum

@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace

namespace HarmonicMeasure.Contact

theorem unitGradient_norm_eq_one (d : ℕ) (a : Ambient d) (ha : a ≠ 0) :
    ‖unitGradient a‖ = 1 := by
  have hp := norm_pos_iff.mpr ha
  simp [unitGradient, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']

theorem inner_unitGradient (d : ℕ) (a : Ambient d) (ha : a ≠ 0) :
    inner ℝ a (unitGradient a) = ‖a‖ := by
  simp only [unitGradient, inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [(norm_pos_iff.mpr ha).ne']

theorem ball_max_directional_nonpos (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (r : ℝ) (y x : Ambient d)
    (hx : x ∈ Metric.closedBall y r) (hmax : IsMaxOn v (Metric.closedBall y r) x)
    (z : Ambient d) (hz : z ∈ Metric.closedBall y r) :
    inner ℝ (gradient v x) (z - x) ≤ 0 := by
  have hcone : z - x ∈ posTangentConeAt (Metric.closedBall y r) x :=
    sub_mem_posTangentConeAt_of_segment_subset ((convex_closedBall y r).segment_subset hx hz)
  have hlocal : IsLocalMaxOn v (Metric.closedBall y r) x := hmax.isLocalMaxOn
  have hd : HasFDerivWithinAt v (fderiv ℝ v x) (Metric.closedBall y r) x :=
    (hv.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt
  have h := hlocal.hasFDerivWithinAt_nonpos hd hcone
  rwa [← inner_gradient_left] at h

theorem ball_max_center_eq_of_gradient_ne_zero (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (r : ℝ) (hr : 0 < r) (y x : Ambient d)
    (hx : x ∈ Metric.sphere y r) (hmax : IsMaxOn v (Metric.closedBall y r) x)
    (hg : gradient v x ≠ 0) :
    y = x - r • unitGradient (gradient v x) := by
  let a := gradient v x
  let n := unitGradient a
  have hga : a ≠ 0 := hg
  have hgp : 0 < ‖a‖ := norm_pos_iff.mpr hga
  have hn : ‖n‖ = 1 := unitGradient_norm_eq_one d a hga
  have hxy : ‖x - y‖ = r := by simpa only [dist_eq_norm] using Metric.mem_sphere.mp hx
  let z := y + r • n
  have hz : z ∈ Metric.closedBall y r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    dsimp [z]
    simp [norm_smul, hn, abs_of_pos hr]
  have hdir := ball_max_directional_nonpos d v hv r y x
    (Metric.sphere_subset_closedBall hx) hmax z hz
  have hzx : z - x = r • n - (x - y) := by dsimp [z]; module
  have hgn : inner ℝ a n = ‖a‖ := inner_unitGradient d a hga
  change inner ℝ a (z - x) ≤ 0 at hdir
  rw [hzx, inner_sub_right, inner_smul_right, hgn] at hdir
  have hdot : r ≤ inner ℝ n (x - y) := by
    have h := mul_le_mul_of_nonneg_left (show r * ‖a‖ ≤ inner ℝ a (x - y) by linarith)
      (inv_nonneg.mpr hgp.le)
    have heq : ‖a‖⁻¹ * (r * ‖a‖) = r := by field_simp [hgp.ne']
    rw [heq] at h
    simpa [n, unitGradient, inner_smul_left] using h
  have hnorm : ‖(x - y) - r • n‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hn, mul_one, hxy, inner_smul_right]
    have hdot' : r ≤ inner ℝ (x - y) n := by
      calc
        r ≤ inner ℝ n (x - y) := hdot
        _ = inner ℝ (x - y) n := real_inner_comm _ _
    have hprod := mul_le_mul_of_nonneg_left hdot' hr.le
    nlinarith
  have hzero : (x - y) - r • n = 0 :=
    norm_eq_zero.mp (by nlinarith [norm_nonneg ((x - y) - r • n)])
  have heq : x - y = r • n := sub_eq_zero.mp hzero
  change y = x - r • n
  calc
    y = x - (x - y) := by abel
    _ = x - r • n := by rw [heq]

end HarmonicMeasure.Contact

