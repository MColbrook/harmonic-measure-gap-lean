module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section


/-! Elementary kernel-checked coefficient gap for the explicit inner R and
outer 4R annulus. No transcendental numerical execution is used. -/
open scoped NNReal ENNReal
namespace HarmonicMeasure.Approximation

theorem annular_power_gap (q : ℕ) (hq : 0 < q) {R a p : ℝ}
    (hR : 0 < R) (ha : 0 ≤ a)
    (h : a/(5*R/4)^q ≤ p+a/(15*R/4)^q) :
    (a/(5*R/4)^q)/2 ≤ p := by
  have hD : 0 < (5*R/4)^q := pow_pos (by positivity) _
  have hPow : (3 : ℝ) ≤ 3^q := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    rw [pow_succ]
    have hp : (1 : ℝ) ≤ 3^j := one_le_pow₀ (by norm_num)
    nlinarith only [hp]
  have hScale : (15*R/4)^q=3^q*(5*R/4)^q := by
    rw [←mul_pow]
    congr 1
    ring
  have hUpper : a/(15*R/4)^q ≤ (a/(5*R/4)^q)/3 := by
    rw [hScale]
    calc
      _ ≤ a/(3*(5*R/4)^q) := div_le_div_of_nonneg_left ha (by positivity)
        (mul_le_mul_of_nonneg_right hPow hD.le)
      _ = _ := by ring
  have hn : 0 ≤ a/(5*R/4)^q := div_nonneg ha hD.le
  linarith only [h,hUpper,hn]

end HarmonicMeasure.Approximation
