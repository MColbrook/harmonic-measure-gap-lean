module

public import HarmonicMeasure.ContactGeometry.NormalDerivative
public import HarmonicMeasure.ContactGeometry.ContactHopf
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section


/-! The genuine tangential second-order inequality at a ball maximum.
A real circle on the actual sphere supplies the second variation; no
matrix positivity or tangential Hessian bound is assumed.
-/
noncomputable section
open MeasureTheory Set Filter
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace

namespace HarmonicMeasure.Contact

def sphereCurve (d : ℕ) (y : Ambient d) (r : ℝ) (n a : Ambient d) (t : ℝ) : Ambient d :=
  y + r • (Real.cos t • n + Real.sin t • a)

def sphereCurveTangent (d : ℕ) (r : ℝ) (n a : Ambient d) (t : ℝ) : Ambient d :=
  r • ((-Real.sin t) • n + Real.cos t • a)

theorem sphereCurve_hasDerivAt (d : ℕ) (y : Ambient d) (r : ℝ) (n a : Ambient d) (t : ℝ) :
    HasDerivAt (sphereCurve d y r n a) (sphereCurveTangent d r n a t) t := by
  have hc := (Real.hasDerivAt_cos t).smul_const n
  have hs := (Real.hasDerivAt_sin t).smul_const a
  convert! (hasDerivAt_const t y).add ((hc.add hs).const_smul r) using 1 <;>
    simp [sphereCurve, sphereCurveTangent]

theorem sphereCurveTangent_hasDerivAt_zero (d : ℕ) (r : ℝ) (n a : Ambient d) :
    HasDerivAt (sphereCurveTangent d r n a) (-r • n) 0 := by
  have hs := (Real.hasDerivAt_sin (0 : ℝ)).neg.smul_const n
  have hc := (Real.hasDerivAt_cos (0 : ℝ)).smul_const a
  convert! (hs.add hc).const_smul r using 1 <;> simp [sphereCurveTangent]

theorem sphereCurve_mem_ball (d : ℕ) (y : Ambient d) (r : ℝ) (hr : 0 ≤ r)
    (n a : Ambient d) (hn : ‖n‖ = 1) (ha : ‖a‖ = 1) (horth : inner ℝ n a = 0) (t : ℝ) :
    sphereCurve d y r n a t ∈ Metric.closedBall y r := by
  have hsq := norm_add_sq_real (Real.cos t • n) (Real.sin t • a)
  simp only [norm_smul, Real.norm_eq_abs, hn, ha, mul_one, inner_smul_left,
    inner_smul_right, horth, mul_zero, zero_mul, add_zero, sq_abs] at hsq
  have hunit : ‖Real.cos t • n + Real.sin t • a‖ = 1 := by
    nlinarith [Real.cos_sq_add_sin_sq t, norm_nonneg (Real.cos t • n + Real.sin t • a)]
  rw [Metric.mem_closedBall, dist_eq_norm]
  simp only [sphereCurve, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, hunit, mul_one, le_refl]

theorem curve_second_derivative_zero (d : ℕ) (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v)
    (c c' : ℝ → Ambient d) (c'' : Ambient d)
    (hc : ∀ t, HasDerivAt c (c' t) t) (hcc : HasDerivAt c' c'' 0) :
    deriv (deriv (fun t : ℝ => v (c t))) 0 =
      inner ℝ (c' 0) (rawHessian v (c 0) (c' 0)) + inner ℝ (gradient v (c 0)) c'' := by
  have hD : deriv (fun t : ℝ => v (c t)) =
      (fun t => inner ℝ (gradient v (c t)) (c' t)) := by
    funext t
    have hcomp := (hv.differentiable (by simp) (c t)).hasFDerivAt.comp_hasDerivAt t (hc t)
    have heq : deriv (fun s : ℝ => v (c s)) t = (fderiv ℝ v (c t)) (c' t) := by
      simpa only [Function.comp_def] using hcomp.deriv
    exact heq.trans inner_gradient_left.symm
  rw [hD]
  have hg := ((smooth_gradient d v hv).differentiable (by simp) (c 0)).hasFDerivAt.comp_hasDerivAt 0 (hc 0)
  have hi := HasDerivAt.inner ℝ hg hcc
  convert! hi.deriv using 1 <;> simp [Function.comp_def, real_inner_comm, add_comm, rawHessian]

theorem maximizer_unit_tangent_hessian_bound (d : ℕ) (hd : 0 < d)
    (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) (r : ℝ) (hr : 0 < r)
    (y x : Ambient d) (hx : x ∈ Metric.closedBall y r)
    (hmax : IsMaxOn v (Metric.closedBall y r) x)
    (htrace : ∀ z ∈ Metric.closedBall y r, 0 < hessianTrace v z)
    (a : Ambient d) (ha : ‖a‖ = 1) (horth : inner ℝ (normalMap d v x) a = 0) :
    r * inner ℝ a (rawHessian v x a) ≤ ‖gradient v x‖ := by
  have hg := maximizer_gradient_ne_zero d hd v hv r hr y x hx hmax htrace
  obtain ⟨hxS, hgn, hout, hcenter⟩ := maximizer_is_genuine_contact d hd v hv r hr y x hx hmax htrace
  let n := normalMap d v x
  have hn : ‖n‖ = 1 := unitGradient_norm_eq_one d (gradient v x) hg
  have hc0 : sphereCurve d y r n a 0 = x := by
    have hp : y + r • n = x := ((sub_eq_iff_eq_add).mp hcenter.symm).symm
    simpa [sphereCurve] using hp
  have hlocal : IsLocalMax (fun t => v (sphereCurve d y r n a t)) 0 := by
    filter_upwards [] with t
    rw [hc0]
    exact hmax (sphereCurve_mem_ball d y r hr.le n a hn ha horth t)
  have hcont : ContinuousAt (fun t => v (sphereCurve d y r n a t)) 0 := by
    exact hv.continuous.continuousAt.comp (sphereCurve_hasDerivAt d y r n a 0).continuousAt
  have hnon := second_deriv_nonpos_of_localMax hlocal hcont
  rw [curve_second_derivative_zero d v hv _ _ (-r • n)
    (sphereCurve_hasDerivAt d y r n a) (sphereCurveTangent_hasDerivAt_zero d r n a), hc0] at hnon
  have hdot : inner ℝ (gradient v x) n = ‖gradient v x‖ := inner_unitGradient d _ hg
  simp only [sphereCurveTangent, Real.sin_zero, Real.cos_zero, neg_zero, zero_smul,
    one_smul, zero_add, map_smul, inner_smul_left, inner_smul_right, hdot, starRingEnd_apply, star_trivial] at hnon
  by_contra hnBound
  have hp : 0 < r * (r * inner ℝ a (rawHessian v x a) - ‖gradient v x‖) :=
    mul_pos hr (by linarith)
  nlinarith

theorem maximizer_tangent_hessian_bound (d : ℕ) (hd : 0 < d)
    (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) (r : ℝ) (hr : 0 < r)
    (y x : Ambient d) (hx : x ∈ Metric.closedBall y r)
    (hmax : IsMaxOn v (Metric.closedBall y r) x)
    (htrace : ∀ z ∈ Metric.closedBall y r, 0 < hessianTrace v z)
    (a : Ambient d) (horth : inner ℝ (normalMap d v x) a = 0) :
    r * inner ℝ a (rawHessian v x a) ≤ ‖gradient v x‖ * ‖a‖ ^ 2 := by
  by_cases ha0 : a = 0
  · simp [ha0]
  have hnorm : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  let u := ‖a‖⁻¹ • a
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm), inv_mul_cancel₀ hnorm.ne']
  have huo : inner ℝ (normalMap d v x) u = 0 := by simp [u, inner_smul_right, horth]
  have hb := maximizer_unit_tangent_hessian_bound d hd v hv r hr y x hx hmax htrace u hu huo
  have hau : a = ‖a‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hnorm.ne']
  have hscale : inner ℝ a (rawHessian v x a) = ‖a‖ ^ 2 * inner ℝ u (rawHessian v x u) := by
    conv_lhs => rw [hau]
    simp only [map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    ring
  have hmul := mul_le_mul_of_nonneg_right hb (sq_nonneg ‖a‖)
  rw [hscale]
  nlinarith

end HarmonicMeasure.Contact

