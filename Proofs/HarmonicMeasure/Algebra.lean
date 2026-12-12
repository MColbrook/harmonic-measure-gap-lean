module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# Scalar algebra in *A dimension-independent gap for harmonic measure*

These are scalar statements, not statements about harmonic measure.  In
particular no analytic estimate from the paper is installed as an axiom.
The correspondence and the missing analytic obligations are recorded in the
statement inventory.  Arithmetic uses Mathlib's proof-producing `ring`,
`field_simp`, `linarith`, and `nlinarith` tactics.
-/

noncomputable section

namespace HarmonicMeasure

/-- The quadratic coefficient in Theorem 1.2, with `m = d - 1`. -/
def quadraticCoefficient (m a : ℝ) : ℝ := 1 + a + 2 * a / m

/-- The positive quadratic root, written without a choice of an unspecified root. -/
def positiveRoot (m a : ℝ) : ℝ :=
  (Real.sqrt (1 + 4 * quadraticCoefficient m a * a) - 1) /
    (2 * quadraticCoefficient m a)

theorem quadratic_root_properties {m a : ℝ} (hm : 0 < m) (ha : 0 < a) :
    0 < positiveRoot m a ∧
    quadraticCoefficient m a * positiveRoot m a ^ 2 + positiveRoot m a - a = 0 := by
  let k := quadraticCoefficient m a
  have hk : 0 < k := by dsimp [k, quadraticCoefficient]; positivity
  have hdisc : 0 ≤ 1 + 4 * k * a := by positivity
  have hs : (Real.sqrt (1 + 4 * k * a)) ^ 2 = 1 + 4 * k * a :=
    Real.sq_sqrt hdisc
  have hs0 := Real.sqrt_nonneg (1 + 4 * k * a)
  have hs1 : 1 < Real.sqrt (1 + 4 * k * a) := by nlinarith
  change 0 < (Real.sqrt (1 + 4 * k * a) - 1) / (2 * k) ∧ _
  constructor
  · exact div_pos (by linarith) (by positivity)
  · change k * ((Real.sqrt (1 + 4 * k * a) - 1) / (2 * k)) ^ 2 +
        (Real.sqrt (1 + 4 * k * a) - 1) / (2 * k) - a = 0
    generalize hr : Real.sqrt (1 + 4 * k * a) = r at *
    field_simp [ne_of_gt hk]
    nlinarith [congrArg (fun z : ℝ => k * z) hs]

theorem quadratic_positive_root_unique {m a t u : ℝ}
    (hm : 0 < m) (ha : 0 < a) (ht : 0 < t) (hu : 0 < u)
    (hqt : quadraticCoefficient m a * t ^ 2 + t - a = 0)
    (hqu : quadraticCoefficient m a * u ^ 2 + u - a = 0) : t = u := by
  have hk : 0 < quadraticCoefficient m a := by
    dsimp [quadraticCoefficient]; positivity
  have hfactor :
      (t - u) * (quadraticCoefficient m a * (t + u) + 1) = 0 := by
    nlinarith [hqt, hqu]
  rcases mul_eq_zero.mp hfactor with h | h
  · linarith
  · have : 0 < quadraticCoefficient m a * (t + u) + 1 := by positivity
    linarith

/-- The scalar inequality (6.4) implies the finite-dimensional root bound.
The scalar inequality is an explicit hypothesis, not a proved analytic premise. -/
theorem scalar_inequality_implies_root_bound {m a x : ℝ}
    (hm : 0 < m) (ha : 0 < a) (hx : 0 ≤ x)
    (h : (1 + a) * x - a + (2 * a / m) * x ^ 2 / (1 + x) ≤ 0) :
    x ≤ positiveRoot m a := by
  have hden : 0 < 1 + x := by positivity
  have hmul := (div_le_iff₀ hden).mp
    (show (2 * a / m) * x ^ 2 / (1 + x) ≤ a - (1 + a) * x by linarith)
  have hpoly : quadraticCoefficient m a * x ^ 2 + x - a ≤ 0 := by
    dsimp [quadraticCoefficient]
    nlinarith [hmul]
  obtain ⟨ht, hqt⟩ := quadratic_root_properties hm ha
  have hk : 0 < quadraticCoefficient m a := by
    dsimp [quadraticCoefficient]; positivity
  by_contra hn
  have htx : positiveRoot m a < x := lt_of_not_ge hn
  have hprod : 0 < (x - positiveRoot m a) *
      (quadraticCoefficient m a * (x + positiveRoot m a) + 1) := by positivity
  nlinarith [hprod, hpoly, hqt]

/-- Strict comparison needed to keep the higher-dimensional bound strict
after a supremum: the positive root itself lies below `a / (1 + a)`. -/
theorem positive_root_lt_threshold {m a : ℝ} (hm : 0 < m) (ha : 0 < a) :
    positiveRoot m a < a / (1 + a) := by
  obtain ⟨ht, hqt⟩ := quadratic_root_properties hm ha
  have hgap : 0 < 2 * a / m := by positivity
  have hk : 1 + a < quadraticCoefficient m a := by
    dsimp [quadraticCoefficient]; linarith
  apply (lt_div_iff₀ (by positivity : 0 < 1 + a)).mpr
  by_contra hn
  have hlarge : a ≤ positiveRoot m a * (1 + a) := le_of_not_gt hn
  have hkt : a < quadraticCoefficient m a * positiveRoot m a := by
    nlinarith [mul_pos (sub_pos.mpr hk) ht]
  nlinarith [mul_pos (sub_pos.mpr hkt) ht, hqt]

/-- The algebraic strict comparison in Theorem 1.2. This theorem concerns
the explicit scalar bound; it does not identify a harmonic-measure dimension. -/
theorem finite_bound_lt_exponential_bound {m a d : ℝ}
    (hm : 0 < m) (ha : 0 < a) :
    d - 2 + 1 / (1 - positiveRoot m a) < d - 1 + a := by
  have ht := positive_root_lt_threshold hm ha
  have hthreshold : a / (1 + a) < 1 := by
    apply (div_lt_iff₀ (by positivity : 0 < 1 + a)).mpr
    linarith
  have ht1 : positiveRoot m a < 1 := lt_trans ht hthreshold
  have hcross : positiveRoot m a * (1 + a) < a :=
    (lt_div_iff₀ (by positivity : 0 < 1 + a)).mp ht
  have hinv : 1 / (1 - positiveRoot m a) < 1 + a := by
    apply (div_lt_iff₀ (by linarith : 0 < 1 - positiveRoot m a)).mpr
    nlinarith [hcross]
  linarith

/-- The strict rational comparison used after the uniform gap `2/3`.
This verifies the comparison for every real dimension at least three. -/
theorem bishop_constant_comparison {d : ℝ} (hd : 3 ≤ d) :
    d - (2 : ℝ) / 3 < d - 1 / (d - 1) := by
  have hden : 0 < d - 1 := by linarith
  have h : 1 / (d - 1) < (2 : ℝ) / 3 := by
    apply (div_lt_iff₀ hden).mpr
    nlinarith
  linarith

/-- Exact parameter calculation in Proposition 3.2 at `m = 2`, `u = 1/2`. -/
theorem paraboloid_parameters :
    (1 + ((1 : ℝ) / 2) / 2) ^ (2 : ℕ) = 25 / 16 ∧
    ((2 + 1 : ℝ) / 2) * ((1 + ((1 : ℝ) / 2) / 2) ^ (2 : ℕ) - 1) = 27 / 32 ∧
    (1 - (1 : ℝ) / 2) * (1 + ((1 : ℝ) / 2) / 2) ^ (2 : ℕ) = 25 / 32 ∧
    ((27 : ℝ) / 32 + 25 / 32) / (1 + 27 / 32 + (25 / 32) / 2) = 8 / 11 ∧
    (3 : ℝ) - 8 / 11 = 25 / 11 := by norm_num

/-- Strict dimension-ratio arithmetic in Corollary 6.2: any positive uniform
margin below `4/53` forces the numerical upper bound `102/49`. -/
theorem three_dimensional_ratio_strict {s δ : ℝ} (hs : 2 < s) (hδ : 0 < δ)
    (h : (s - 2) / (s - 1) ≤ (4 : ℝ) / 53 - δ) : s < (102 : ℝ) / 49 := by
  have hden : 0 < s - 1 := by linarith
  have hratio : (s - 2) / (s - 1) < (4 : ℝ) / 53 := by linarith
  have hmul := (div_lt_iff₀ hden).mp hratio
  linarith

end HarmonicMeasure
