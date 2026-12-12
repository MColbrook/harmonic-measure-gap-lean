module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section


set_option autoImplicit false
namespace HarmonicMeasure.Potential

/-- Converting two genuine relative errors to a normalized two-sided law
comparison. This arithmetic lemma is consumed only after both errors are proved. -/
theorem normalized_comparison_of_relative_errors
    (a b m p δ : ℝ) (hm : 0 ≤ m) (hp : 0 ≤ p) (hδ : 0 ≤ δ) (hδsmall : δ ≤ 1 / 4)
    (ha : |a - m * p| ≤ δ * (m * p)) (hb : |b - m| ≤ δ * m) :
    (1 - 4 * δ) * p * b ≤ a ∧ a ≤ (1 + 4 * δ) * p * b := by
  have haL : (1 - δ) * (m * p) ≤ a := by nlinarith [(abs_le.mp ha).1]
  have haU : a ≤ (1 + δ) * (m * p) := by nlinarith [(abs_le.mp ha).2]
  have hbL : (1 - δ) * m ≤ b := by nlinarith [(abs_le.mp hb).1]
  have hbU : b ≤ (1 + δ) * m := by nlinarith [(abs_le.mp hb).2]
  have hmP : 0 ≤ m * p := mul_nonneg hm hp
  constructor
  · calc
      (1 - 4 * δ) * p * b ≤ (1 - 4 * δ) * p * ((1 + δ) * m) :=
        mul_le_mul_of_nonneg_left hbU (mul_nonneg (by linarith) hp)
      _ = ((1 - 4 * δ) * (1 + δ)) * (m * p) := by ring
      _ ≤ (1 - δ) * (m * p) := mul_le_mul_of_nonneg_right (by nlinarith : (1 - 4 * δ) * (1 + δ) ≤ 1 - δ) hmP
      _ ≤ a := haL
  · calc
      a ≤ (1 + δ) * (m * p) := haU
      _ ≤ ((1 + 4 * δ) * (1 - δ)) * (m * p) :=
        mul_le_mul_of_nonneg_right (by nlinarith : 1 + δ ≤ (1 + 4 * δ) * (1 - δ)) hmP
      _ = (1 + 4 * δ) * p * ((1 - δ) * m) := by ring
      _ ≤ (1 + 4 * δ) * p * b := mul_le_mul_of_nonneg_left hbL (mul_nonneg (by linarith) hp)

end HarmonicMeasure.Potential
