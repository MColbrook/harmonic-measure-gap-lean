module

public import HarmonicMeasure.Maximum.MaximumLipschitz
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section


/-!
For fixed center y the actual Q(r,y) is locally semiconvex in positive r.
The quadratic correction is constructed from a compact Hessian bound.
Convexity of each corrected ray, then an attained-maximizer argument,
proves convexity of the actual maximum, rather than assuming it.
-/
noncomputable section
open MeasureTheory Set Filter
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace

namespace HarmonicMeasure.Contact

def correctedRay (d : ℕ) (v : Ambient d → ℝ) (y a : Ambient d) (M t : ℝ) : ℝ :=
  v (y + t • a) + M * t ^ 2

theorem correctedRay_deriv (d : ℕ) (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v)
    (y a : Ambient d) (M t : ℝ) :
    deriv (correctedRay d v y a M) t = inner ℝ (gradient v (y + t • a)) a + 2 * M * t := by
  have hline : HasDerivAt (fun s : ℝ => y + s • a) a t := by
    convert (hasDerivAt_const t y).add ((hasDerivAt_id t).smul_const a) using 1 <;> simp
    funext s
    rfl
  have hc := (hv.differentiable (by simp) (y + t • a)).hasFDerivAt.comp_hasDerivAt t hline
  have hp := ((hasDerivAt_id t).pow 2).const_mul M
  have hh := (hc.add hp).deriv
  convert! hh using 1 <;> simp [correctedRay, Function.comp_def, inner_gradient_left] <;> ring

theorem correctedRay_deriv_deriv (d : ℕ) (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v)
    (y a : Ambient d) (M t : ℝ) :
    deriv (deriv (correctedRay d v y a M)) t =
      inner ℝ a ((rawHessian v (y + t • a)) a) + 2 * M := by
  have hD : deriv (correctedRay d v y a M) =
      (fun s : ℝ => inner ℝ (gradient v (y + s • a)) a + 2 * M * s) := by
    funext s
    exact correctedRay_deriv d v hv y a M s
  rw [hD]
  have hi := HasDerivAt.inner ℝ (line_gradient_hasDerivAt d v hv y a t) (hasDerivAt_const t a)
  have hl := (hasDerivAt_id t).const_mul (2 * M)
  have hh := (hi.add hl).deriv
  convert! hh using 1 <;> simp [real_inner_comm]

theorem hessian_quadratic_abs_le_of_norm_le_one (d : ℕ) (H : Ambient d →L[ℝ] Ambient d)
    (a : Ambient d) (ha : ‖a‖ ≤ 1) : |inner ℝ a (H a)| ≤ ‖H‖ := by
  calc
    |inner ℝ a (H a)| ≤ ‖a‖ * ‖H a‖ := abs_real_inner_le_norm _ _
    _ ≤ 1 * (‖H‖ * 1) := by
      apply mul_le_mul ha _ (norm_nonneg _) zero_le_one
      exact (H.le_opNorm _).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _))
    _ = ‖H‖ := by ring

theorem correctedRay_convexOn (d : ℕ) (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v)
    (y a : Ambient d) (M A B : ℝ) (hM : 0 ≤ M) (hA : 0 ≤ A) (ha : ‖a‖ ≤ 1)
    (hH : ∀ z ∈ Metric.closedBall y B, ‖rawHessian v z‖ ≤ M) :
    ConvexOn ℝ (Set.Icc A B) (correctedRay d v y a M) := by
  have hs : ContDiff ℝ ∞ (correctedRay d v y a M) := by
    unfold correctedRay
    fun_prop
  apply convexOn_of_deriv2_nonneg' (convex_Icc A B)
    (hs.differentiable (by simp)).differentiableOn
  · intro t ht
    have hd : deriv (correctedRay d v y a M) =
        (fun s : ℝ => inner ℝ (gradient v (y + s • a)) a + 2 * M * s) := by
      funext s
      exact correctedRay_deriv d v hv y a M s
    rw [hd]
    have hc : ContDiff ℝ ∞ (fun s : ℝ => inner ℝ (gradient v (y + s • a)) a + 2 * M * s) := by
      have harg : ContDiff ℝ ∞ (fun s : ℝ => y + s • a) := by fun_prop
      have hg := (smooth_gradient d v hv).comp harg
      exact (hg.inner ℝ contDiff_const).add (contDiff_const.mul contDiff_id)
    exact (hc.differentiable (by simp) t).differentiableWithinAt
  · intro t ht
    change 0 ≤ deriv (deriv (correctedRay d v y a M)) t
    rw [correctedRay_deriv_deriv d v hv y a M t]
    have ht0 : 0 ≤ t := hA.trans ht.1
    have hz : y + t • a ∈ Metric.closedBall y B := by
      exact Metric.closedBall_subset_closedBall ht.2 (normalized_point_mem_ball d t ht0 y a ha)
    have hb := (hessian_quadratic_abs_le_of_norm_le_one d (rawHessian v (y + t • a)) a ha).trans
      (hH _ hz)
    linarith [(abs_le.mp hb).1]

theorem ballMaximum_convex_quadratic_of_hessian_bound (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (y : Ambient d) (M A B : ℝ)
    (hM : 0 ≤ M) (hA : 0 < A)
    (hH : ∀ z ∈ Metric.closedBall y B, ‖rawHessian v z‖ ≤ M) :
    ConvexOn ℝ (Set.Icc A B) (fun r => ballMaximum d v r y + M * r ^ 2) := by
  refine ⟨convex_Icc A B, ?_⟩
  intro r₁ hr₁ r₂ hr₂ α β hα hβ hab
  have htI : α * r₁ + β * r₂ ∈ Set.Icc A B := by
    simpa only [smul_eq_mul] using (convex_Icc A B) hr₁ hr₂ hα hβ hab
  have ht0 : 0 < α * r₁ + β * r₂ := hA.trans_le htI.1
  obtain ⟨a, ha, heq⟩ := ballMaximum_normalized_attained d v hv.continuous
    (α * r₁ + β * r₂) ht0 y
  have hc := (correctedRay_convexOn d v hv y a M A B hM hA.le ha hH).2 hr₁ hr₂ hα hβ hab
  have h₁ := le_ballMaximum d v hv.continuous r₁ (hA.le.trans hr₁.1) y (y + r₁ • a)
    (normalized_point_mem_ball d r₁ (hA.le.trans hr₁.1) y a ha)
  have h₂ := le_ballMaximum d v hv.continuous r₂ (hA.le.trans hr₂.1) y (y + r₂ • a)
    (normalized_point_mem_ball d r₂ (hA.le.trans hr₂.1) y a ha)
  simp only [smul_eq_mul, correctedRay] at hc ⊢
  rw [heq] at hc
  exact hc.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add h₁ le_rfl) hα)
    (mul_le_mul_of_nonneg_left (add_le_add h₂ le_rfl) hβ))

theorem ballMaximum_radius_semiconvex (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (y : Ambient d) (A B : ℝ) (hA : 0 < A) (hAB : A ≤ B) :
    ∃ M : ℝ, 0 < M ∧ ConvexOn ℝ (Set.Icc A B)
      (fun r => ballMaximum d v r y + M * r ^ 2) := by
  obtain ⟨x, hx, hm⟩ := (isCompact_closedBall y B).exists_isMaxOn
    ⟨y, Metric.mem_closedBall_self (hA.le.trans hAB)⟩
    (smooth_rawHessian_continuous d v hv).norm.continuousOn
  let M := ‖rawHessian v x‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨M, hM, ballMaximum_convex_quadratic_of_hessian_bound d v hv y M A B hM.le hA ?_⟩
  intro z hz
  exact (hm hz).trans (by dsimp [M]; linarith)

end HarmonicMeasure.Contact

