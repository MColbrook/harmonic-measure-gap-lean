module

public import MainDimensionTheorem

@[expose] public section


/-! Explicit actual-supremum numerical consequences advertised in the paper.
The 25/11 consequence of Prop `parab` is obtained here from the stronger final
strict dimension-three theorem. This alternative proof route does not modify
or assume any earlier main proof. All three are unconditional actual-D/bounds. -/
noncomputable section
set_option autoImplicit false
namespace HarmonicMeasure.Paper

theorem dimension_three_le_twenty_five_elevenths :
    HarmonicMeasure.Analytic.dimensionSup 3 ≤ (25 : ℝ) / 11 := by
  have h := dimension_three_strict_bound
  linarith

theorem dimension_three_shift_strict_bound :
    HarmonicMeasure.Analytic.dimensionSup 3 - 2 < (4 : ℝ) / 49 := by
  have h := dimension_three_strict_bound
  linarith

theorem bourgain_pos (d : ℕ) (hd : 3 ≤ d) :
    0 < HarmonicMeasure.Analytic.bourgainConstant d := by
  have h := bourgain_strict_exp_bound d hd
  have he := exp_neg_two_lt_one_fifth
  linarith

end HarmonicMeasure.Paper
