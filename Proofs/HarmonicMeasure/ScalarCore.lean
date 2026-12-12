module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# Scalar polynomial from Section 6.2

This file defines the exact polynomial in the paper, including the branch at
`t = 0`. Its elementary proofs use Mathlib's kernel-producing `ring` and
`nlinarith` tactics. The transcendental part of the certificate is separate.

Source: M. J. Colbrook and S. Sadeghi, *A dimension-independent gap for harmonic
measure*, 7 December 2026, Section 6.2 and Appendix A.
-/

noncomputable section

namespace HarmonicMeasure.Scalar

def tau : ℝ := 99 / 500
def slope : ℝ := 329 / 500
def target : ℝ := 4 / 53

/-- The value at zero is explicitly one, as stipulated in the paper. -/
def weight (t : ℝ) : ℝ := if t ≤ tau then 1 else tau / t

theorem weight_zero : weight 0 = 1 := by
  norm_num [weight, tau]

/-- Agreement with the source's minimum formula on its positive domain. -/
theorem weight_eq_min (t : ℝ) (ht : 0 < t) : weight t = min 1 (tau / t) := by
  by_cases h : t ≤ tau
  · have hb : (1 : ℝ) ≤ tau / t := (le_div_iff₀ ht).mpr (by simpa using h)
    simp only [weight, ite_eq_left h, min_eq_left hb]
  · have hb : tau / t ≤ (1 : ℝ) := (div_le_one ht).mpr (le_of_not_ge h)
    simp only [weight, ite_eq_right h, min_eq_right hb]

/-- The full right side of equation (6.5), with `L = G`. -/
def cubic (t p : ℝ) : ℝ :=
  let g := weight t
  let j0 := g * (1 - Real.log g)
  let j1 := g * (1 - g / 2)
  (1 + p / 2) ^ 2 * (1 - t + p) * g +
    (1 / 2 : ℝ) * p * (2 * t - p) * (j0 + p * j1 / 2)

/-- Equation (6.5) expanded in ascending powers of `p`. -/
theorem cubic_expansion (t p : ℝ) :
    cubic t p =
      weight t * (1 - t) +
      (weight t * (2 - t) + t * (weight t * (1 - Real.log (weight t)))) * p +
      (weight t * (5 - t) / 4 +
        (t * (weight t * (1 - weight t / 2)) -
          weight t * (1 - Real.log (weight t))) / 2) * p ^ 2 +
      ((weight t - weight t * (1 - weight t / 2)) / 4) * p ^ 3 := by
  unfold cubic
  ring

theorem cubic_small_formula (t p : ℝ) (ht : t ≤ tau) :
    cubic t p - slope * (p - target * t) =
      1 - (1 - slope * target) * t + (2 - slope) * p +
        (3 / 4 : ℝ) * p ^ 2 + (1 / 8 : ℝ) * p ^ 3 := by
  rw [cubic_expansion]
  simp only [weight, ite_eq_left ht, Real.log_one]
  ring

/-- An analytic margin on the entire first branch, including `t = 0`.
It is substantially stronger than the eventual uniform certificate margin. -/
theorem cubic_small_margin (t p : ℝ) (ht : t ≤ tau) (hp : -2 ≤ p) :
    slope * (p - target * t) + (1 / 20 : ℝ) ≤ cubic t p := by
  have hsq := mul_nonneg (sq_nonneg (p + 2 - (2 / 3 : ℝ)))
    (show 0 ≤ p + 2 + (4 / 3 : ℝ) by linarith)
  have hid := cubic_small_formula t p ht
  unfold tau at ht
  unfold slope target at hid ⊢
  nlinarith

/-- Cubic and derivative evaluation used by the certificate. -/
def poly (a b c d p : ℝ) : ℝ := a + p * (b + p * (c + p * d))

def deriv (b c d p : ℝ) : ℝ := b + p * (2 * c + 3 * p * d)

/-- Taylor expansion at the positive tail endpoint. -/
theorem poly_tail_identity (a b c d r x : ℝ) :
    poly a b c d (r + x) =
      poly a b c d r + deriv b c d r * x + (c + 3 * r * d) * x ^ 2 + d * x ^ 3 := by
  unfold poly deriv
  ring

/-- A positive Taylor constant and nonnegative remaining coefficients control
the entire unbounded tail; no bounded truncation of `p` is used. -/
theorem poly_tail_lower (a b c d r δ p : ℝ)
    (hp : r ≤ p) (h0 : δ ≤ poly a b c d r)
    (h1 : 0 ≤ deriv b c d r) (h2 : 0 ≤ c + 3 * r * d) (h3 : 0 ≤ d) :
    δ ≤ poly a b c d p := by
  have hx : 0 ≤ p - r := sub_nonneg.mpr hp
  have hx3 : 0 ≤ (p - r) ^ 3 := pow_nonneg hx 3
  have ha := mul_nonneg h1 hx
  have hb := mul_nonneg h2 (sq_nonneg (p - r))
  have hc := mul_nonneg h3 hx3
  have hi := poly_tail_identity a b c d r (p - r)
  have he : r + (p - r) = p := by ring
  rw [he] at hi
  linarith

/-- The four Bernstein coefficients used in Appendix A, with an explicit
algebraic reconstruction identity. -/
theorem poly_bernstein_identity (a b c d u v z : ℝ) :
    poly a b c d ((1 - z) * u + z * v) =
      (1 - z) ^ 3 * poly a b c d u +
      3 * (1 - z) ^ 2 * z *
        (poly a b c d u + (v - u) * deriv b c d u / 3) +
      3 * (1 - z) * z ^ 2 *
        (poly a b c d v - (v - u) * deriv b c d v / 3) +
      z ^ 3 * poly a b c d v := by
  unfold poly deriv
  ring

theorem poly_bernstein_lower (a b c d u v δ p : ℝ)
    (huv : u < v) (hp : p ∈ Set.Icc u v)
    (h0 : δ ≤ poly a b c d u)
    (h1 : δ ≤ poly a b c d u + (v - u) * deriv b c d u / 3)
    (h2 : δ ≤ poly a b c d v - (v - u) * deriv b c d v / 3)
    (h3 : δ ≤ poly a b c d v) : δ ≤ poly a b c d p := by
  let z := (p - u) / (v - u)
  have hv : 0 < v - u := sub_pos.mpr huv
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hp.1) hv.le
  have hz1 : z ≤ 1 := (div_le_one hv).mpr (by linarith [hp.2])
  have h1z : 0 ≤ 1 - z := sub_nonneg.mpr hz1
  have he : (1 - z) * u + z * v = p := by
    dsimp [z]
    field_simp [ne_of_gt hv]
    <;> ring
  have q0 := mul_le_mul_of_nonneg_left h0 (pow_nonneg h1z 3)
  have q1 := mul_le_mul_of_nonneg_left h1
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (sq_nonneg (1 - z))) hz)
  have q2 := mul_le_mul_of_nonneg_left h2
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) h1z) (sq_nonneg z))
  have q3 := mul_le_mul_of_nonneg_left h3 (pow_nonneg hz 3)
  have hi := poly_bernstein_identity a b c d u v z
  rw [he] at hi
  calc
    δ = (1 - z) ^ 3 * δ + 3 * (1 - z) ^ 2 * z * δ +
        3 * (1 - z) * z ^ 2 * δ + z ^ 3 * δ := by ring
    _ ≤ (1 - z) ^ 3 * poly a b c d u +
        3 * (1 - z) ^ 2 * z *
          (poly a b c d u + (v - u) * deriv b c d u / 3) +
        3 * (1 - z) * z ^ 2 *
          (poly a b c d v - (v - u) * deriv b c d v / 3) +
        z ^ 3 * poly a b c d v :=
      add_le_add (add_le_add (add_le_add q0 q1) q2) q3
    _ = poly a b c d p := hi.symm

end HarmonicMeasure.Scalar
