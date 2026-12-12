module

public import HarmonicMeasure.Relaxation.Minorants

@[expose] public section


noncomputable section
open Set
set_option autoImplicit false

namespace HarmonicMeasure.Relaxation

def positiveCorrection (h : ℝ) : ℝ := (max h 0)^2/(1+max h 0)
def supportSlope (ξ : ℝ) : ℝ := ξ*(ξ+2)/(1+ξ)^2

theorem positiveCorrection_nonnegative (h : ℝ) : 0 ≤ positiveCorrection h := by
  unfold positiveCorrection
  exact div_nonneg (sq_nonneg _) (by have := le_max_right h 0; linarith)

theorem positiveCorrection_continuous : Continuous positiveCorrection := by
  have hp : Continuous (fun h : ℝ => max h 0) := continuous_id.max continuous_const
  unfold positiveCorrection
  exact (hp.pow 2).div (continuous_const.add hp) (fun h =>
    ne_of_gt (by have := le_max_right h 0; linarith))

theorem positiveCorrection_le_abs (h : ℝ) : positiveCorrection h ≤ |h| := by
  have hp : 0 ≤ max h 0 := le_max_right _ _
  have hden : 0 < 1+max h 0 := by positivity
  have hq : (max h 0)^2/(1+max h 0) ≤ max h 0 :=
    (div_le_iff₀ hden).mpr (by nlinarith)
  exact hq.trans (max_le (le_abs_self h) (abs_nonneg h))

theorem supportSlope_nonnegative {ξ : ℝ} (hξ : 0 ≤ ξ) : 0 ≤ supportSlope ξ := by
  unfold supportSlope
  exact div_nonneg (mul_nonneg hξ (by linarith)) (sq_nonneg _)

/-- Exact supporting affine inequality, including every negative curvature. -/
theorem positiveCorrection_tangent {ξ : ℝ} (hξ : 0 ≤ ξ) (h : ℝ) :
    positiveCorrection ξ+supportSlope ξ*(h-ξ) ≤ positiveCorrection h := by
  have hdenξ : 0 < 1+ξ := by positivity
  by_cases hh : 0 ≤ h
  · have hdenh : 0 < 1+h := by positivity
    have heq : positiveCorrection h-positiveCorrection ξ-supportSlope ξ*(h-ξ) =
        (h-ξ)^2/((1+h)*(1+ξ)^2) := by
      simp only [positiveCorrection, max_eq_left hh, max_eq_left hξ, supportSlope]
      field_simp [ne_of_gt hdenξ, ne_of_gt hdenh]
      <;> ring
    have hnon := div_nonneg (sq_nonneg (h-ξ)) (mul_pos hdenh (sq_pos_of_pos hdenξ)).le
    rw [← heq] at hnon
    linarith
  · have hh' : h ≤ 0 := (lt_of_not_ge hh).le
    have hq : positiveCorrection h = 0 := by simp [positiveCorrection, max_eq_right hh']
    have hconstant : positiveCorrection ξ-supportSlope ξ*ξ = -ξ^2/(1+ξ)^2 := by
      simp only [positiveCorrection, max_eq_left hξ, supportSlope]
      field_simp [ne_of_gt hdenξ]
      <;> ring
    have hmul := mul_nonpos_of_nonneg_of_nonpos (supportSlope_nonnegative hξ) hh'
    have hnegative : -ξ^2/(1+ξ)^2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg ξ)) (sq_nonneg _)
    rw [hq]
    nlinarith

theorem positiveCorrection_monotone : Monotone positiveCorrection := by
  intro x y hxy
  by_cases hx : 0 ≤ x
  · have hnon := mul_nonneg (supportSlope_nonnegative hx) (sub_nonneg.mpr hxy)
    have htangent := positiveCorrection_tangent hx y
    linarith
  · have hx' : x ≤ 0 := (lt_of_not_ge hx).le
    simpa only [positiveCorrection, max_eq_right hx', zero_pow (by decide : (2 : ℕ) ≠ 0),
      add_zero, zero_div] using positiveCorrection_nonnegative y

theorem positiveCorrection_convex : ConvexOn ℝ univ positiveCorrection := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  change positiveCorrection (a*x+b*y) ≤ a*positiveCorrection x+b*positiveCorrection y
  let z : ℝ := a*x+b*y
  change positiveCorrection z ≤ a*positiveCorrection x+b*positiveCorrection y
  by_cases hz : 0 ≤ z
  · have hx := positiveCorrection_tangent hz x
    have hy := positiveCorrection_tangent hz y
    have hsum := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    have heq : a*(positiveCorrection z+supportSlope z*(x-z))+
        b*(positiveCorrection z+supportSlope z*(y-z)) = positiveCorrection z := by
      calc
        _ = (a+b)*positiveCorrection z+supportSlope z*(a*x+b*y-(a+b)*z) := by ring
        _ = positiveCorrection z := by rw [hab]; dsimp [z]; ring
    rw [heq] at hsum
    exact hsum
  · have hz' : z ≤ 0 := (lt_of_not_ge hz).le
    have hq : positiveCorrection z = 0 := by simp [positiveCorrection, max_eq_right hz']
    rw [hq]
    exact add_nonneg (mul_nonneg ha (positiveCorrection_nonnegative x))
      (mul_nonneg hb (positiveCorrection_nonnegative y))


end HarmonicMeasure.Relaxation
