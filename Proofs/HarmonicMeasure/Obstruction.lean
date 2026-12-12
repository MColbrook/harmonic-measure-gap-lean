module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# Scalar two-point obstruction

This file formalizes the two-point distribution arithmetic in Theorem 6.3
of *A dimension-independent gap for harmonic measure*. It does not assert
that the distribution is realized by any equilibrium potential, or prove
the analytic scalar inequalities for harmonic measure.

`mean m f` is the weighted sum for the two atoms `0` and `highPoint m`.
The weights are proved to be probabilities when `m ≥ 2`. The endpoint
minorant theorem works for every real endpoint weight `g` and every
function satisfying the two required endpoint inequalities.

The asymptotic proof reuses Michael Stoll's
`Real.tendsto_one_add_pow_exp_of_tendsto` from Mathlib's
`Analysis/SpecialFunctions/Complex/LogBounds.lean`, and Mathlib's
`tendsto_natCast_div_add_atTop` and standard limit arithmetic. Mathlib is
credited in the project attribution and dependency records.
-/

noncomputable section

open Filter
open scoped Topology

namespace HarmonicMeasure.Obstruction

/-- The finite-dimensional coefficient `((m+1)/(m-1))^(m+1)`. -/
def coefficient (m : ℕ) : ℝ :=
  (((m : ℝ) + 1) / ((m : ℝ) - 1)) ^ (m + 1)

/-- Nonzero atom in the obstruction distribution. -/
def highPoint (m : ℕ) : ℝ := (m : ℝ) / ((m : ℝ) - 1)

/-- Probability of the nonzero atom. -/
def highProbability (m : ℕ) : ℝ := 1 / (1 + coefficient m)

/-- Scalar lower obstruction value from Theorem 6.3. -/
def lowerBound (m : ℕ) : ℝ :=
  (m : ℝ) / (((m : ℝ) - 1) * coefficient m - 1)

/-- Expectation against the explicitly specified two-point probability weights. -/
def mean (m : ℕ) (f : ℝ → ℝ) : ℝ :=
  (1 - highProbability m) * f 0 + highProbability m * f (highPoint m)

/-- The scalar functional (5.1) at `t = 2`, with the integral represented
by its real value `i`. Its coefficient vanishes at both obstruction atoms. -/
def endpoint (m : ℕ) (h g i : ℝ) : ℝ :=
  (1 + 2 * h / (m : ℝ)) ^ m * (1 / 2 + h - 1) * g +
    h * (1 - (1 - 1 / (m : ℝ)) * h) * i

theorem coefficient_gt_one {m : ℕ} (hm : 2 ≤ m) : 1 < coefficient m := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hden : 0 < (m : ℝ) - 1 := by linarith
  have hbase : 1 < ((m : ℝ) + 1) / ((m : ℝ) - 1) := by
    apply (lt_div_iff₀ hden).mpr
    linarith
  exact one_lt_pow₀ hbase (Nat.succ_ne_zero m)

/-- Both masses are strictly positive and sum to one. -/
theorem probability_weights {m : ℕ} (hm : 2 ≤ m) :
    0 < highProbability m ∧ 0 < 1 - highProbability m ∧
      (1 - highProbability m) + highProbability m = 1 := by
  have hA := coefficient_gt_one hm
  have hp : 0 < highProbability m := by unfold highProbability; positivity
  have hp1 : highProbability m < 1 := by
    unfold highProbability
    apply (div_lt_iff₀ (by linarith : 0 < 1 + coefficient m)).mpr
    linarith
  exact ⟨hp, by linarith, by ring⟩

theorem lowerBound_pos {m : ℕ} (hm : 2 ≤ m) : 0 < lowerBound m := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hA := coefficient_gt_one hm
  unfold lowerBound
  apply div_pos (by linarith)
  nlinarith [mul_nonneg (show 0 ≤ (m : ℝ) - 2 by linarith)
    (show 0 ≤ coefficient m by linarith)]

/-- The mean of the identity is the value stated in the paper. -/
theorem mean_identity {m : ℕ} (hm : 2 ≤ m) :
    mean m (fun h => h) = highPoint m / (1 + coefficient m) := by
  simp only [mean, highProbability, mul_zero, zero_add]
  ring

theorem endpoint_at_zero (m : ℕ) (g i : ℝ) : endpoint m 0 g i = -g / 2 := by
  simp [endpoint]
  <;> ring

theorem endpoint_at_high {m : ℕ} (hm : 2 ≤ m) (g i : ℝ) :
    endpoint m (highPoint m) g i = coefficient m * g / 2 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmne : (m : ℝ) ≠ 0 := by linarith
  have hdenne : (m : ℝ) - 1 ≠ 0 := by linarith
  have hb : 1 + 2 * highPoint m / (m : ℝ) =
      ((m : ℝ) + 1) / ((m : ℝ) - 1) := by
    unfold highPoint
    field_simp [hmne, hdenne]
    <;> ring
  have hv : (1 / 2 : ℝ) + highPoint m - 1 =
      (((m : ℝ) + 1) / ((m : ℝ) - 1)) / 2 := by
    unfold highPoint
    field_simp [hdenne]
    <;> ring
  have hi : highPoint m * (1 - (1 - 1 / (m : ℝ)) * highPoint m) = 0 := by
    unfold highPoint
    field_simp [hmne, hdenne]
    <;> ring
  unfold endpoint
  rw [hb, hv, hi]
  simp only [coefficient, pow_succ]
  ring

/-- The scalar parameter has the prescribed mean curvature ratio. -/
theorem lowerBound_ratio {m : ℕ} (hm : 2 ≤ m) :
    lowerBound m / (1 + lowerBound m) = mean m (fun h => h) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hA := coefficient_gt_one hm
  have hd : 0 < ((m : ℝ) - 1) * coefficient m - 1 := by
    nlinarith [mul_nonneg (show 0 ≤ (m : ℝ) - 2 by linarith)
      (show 0 ≤ coefficient m by linarith)]
  have hmne : (m : ℝ) - 1 ≠ 0 := by linarith
  have hAne : 1 + coefficient m ≠ 0 := by linarith
  rw [mean_identity hm]
  unfold lowerBound highPoint
  field_simp [hmne, hAne, ne_of_gt hd]
  <;> nlinarith

/-- The endpoint values cancel for every weight at `t = 2`. -/
theorem endpoint_cancellation {m : ℕ} (hm : 2 ≤ m) (g : ℝ) :
    (1 - highProbability m) * (-g / 2) +
      highProbability m * (coefficient m * g / 2) = 0 := by
  have hA := coefficient_gt_one hm
  have hAne : 1 + coefficient m ≠ 0 := by linarith
  unfold highProbability
  field_simp [hAne]
  <;> ring

/-- Every value of the weight and integral cancels under the two-point law. -/
theorem endpoint_mean_zero {m : ℕ} (hm : 2 ≤ m) (g : ℝ) (i : ℝ → ℝ) :
    mean m (fun h => endpoint m h g (i h)) = 0 := by
  change (1 - highProbability m) * endpoint m 0 g (i 0) +
    highProbability m * endpoint m (highPoint m) g (i (highPoint m)) = 0
  rw [endpoint_at_zero, endpoint_at_high hm]
  exact endpoint_cancellation hm g

/-- Every scalar minorant of the two endpoint values has nonpositive mean.
This is finite distribution arithmetic; the endpoint inequalities are explicit premises. -/
theorem minorant_mean_nonpos {m : ℕ} (hm : 2 ≤ m)
    (B : ℝ → ℝ) (g : ℝ) (h0 : B 0 ≤ -g / 2)
    (hH : B (highPoint m) ≤ coefficient m * g / 2) : mean m B ≤ 0 := by
  obtain ⟨hp, hp0, _⟩ := probability_weights hm
  calc
    mean m B ≤ (1 - highProbability m) * (-g / 2) +
        highProbability m * (coefficient m * g / 2) := by
      unfold mean
      exact add_le_add (mul_le_mul_of_nonneg_left h0 hp0.le)
        (mul_le_mul_of_nonneg_left hH hp.le)
    _ = 0 := endpoint_cancellation hm g

/-- Exact three-dimensional obstruction arithmetic (`m = d-1 = 2`). -/
theorem dimension_three_values :
    coefficient 2 = 27 ∧ highPoint 2 = 2 ∧
      highProbability 2 = 1 / 28 ∧ mean 2 (fun h => h) = 1 / 14 ∧
        lowerBound 2 = 1 / 13 := by
  norm_num [coefficient, highPoint, highProbability, mean, lowerBound]

/-- The coefficient tends to `exp 2` along natural dimensions. -/
theorem coefficient_tendsto :
    Tendsto coefficient atTop (𝓝 (Real.exp 2)) := by
  have hmul : Tendsto (fun m : ℕ => (m : ℝ) * (2 / ((m : ℝ) - 1)))
      atTop (𝓝 (2 : ℝ)) := by
    convert (tendsto_natCast_div_add_atTop (-1 : ℝ)).const_mul 2 using 1
    · ext m
      ring
    · norm_num
  have hpow := Real.tendsto_one_add_pow_exp_of_tendsto hmul
  have hden : Tendsto (fun m : ℕ => (m : ℝ) - 1) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1 : ℝ)
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hg : Tendsto (fun m : ℕ => 2 / ((m : ℝ) - 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop hden
  have hbase : Tendsto (fun m : ℕ => 1 + 2 / ((m : ℝ) - 1))
      atTop (𝓝 (1 : ℝ)) := by simpa using tendsto_const_nhds.add hg
  have hprod := hpow.mul hbase
  simp only [mul_one] at hprod
  apply hprod.congr'
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmne : (m : ℝ) - 1 ≠ 0 := by linarith
  have hb : ((m : ℝ) + 1) / ((m : ℝ) - 1) = 1 + 2 / ((m : ℝ) - 1) := by
    field_simp [hmne]
    <;> ring
  simp only [coefficient, hb, pow_succ]

/-- The scalar obstruction lower values tend to `exp (-2)`.
This does not identify a limit of harmonic-measure dimensions. -/
theorem lowerBound_tendsto :
    Tendsto lowerBound atTop (𝓝 (Real.exp (-2))) := by
  have hinv : Tendsto (fun m : ℕ => 1 / (m : ℝ)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (1 : ℝ)) :=
    tendsto_const_nhds
  have hden : Tendsto
      (fun m : ℕ => (1 - 1 / (m : ℝ)) * coefficient m - 1 / (m : ℝ))
      atTop (𝓝 (Real.exp 2)) := by
    simpa using ((hone.sub hinv).mul coefficient_tendsto).sub hinv
  have hdiv := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).div
    hden (Real.exp_ne_zero 2)
  change Tendsto
    (fun m : ℕ => 1 / ((1 - 1 / (m : ℝ)) * coefficient m - 1 / (m : ℝ)))
    atTop (𝓝 (1 / Real.exp 2)) at hdiv
  have hlimit : Tendsto
      (fun m : ℕ => 1 / ((1 - 1 / (m : ℝ)) * coefficient m - 1 / (m : ℝ)))
      atTop (𝓝 (Real.exp (-2))) := by
    simpa only [Real.exp_neg, one_div] using hdiv
  apply hlimit.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hmne : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have heq : (1 - 1 / (m : ℝ)) * coefficient m - 1 / (m : ℝ) =
      (((m : ℝ) - 1) * coefficient m - 1) / (m : ℝ) := by
    field_simp [hmne]
    <;> ring
  rw [heq, one_div_div]
  rfl

end HarmonicMeasure.Obstruction
