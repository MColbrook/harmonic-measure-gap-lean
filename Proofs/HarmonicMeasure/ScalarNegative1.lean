module

public import HarmonicMeasure.ScalarLarge
public import HarmonicMeasure.ScalarBound10
public import HarmonicMeasure.ScalarBound11
public import HarmonicMeasure.ScalarBound12
public import HarmonicMeasure.ScalarBound13

@[expose] public section


/-! Algebraic reconstruction of the four Bernstein coefficients on
(-7 / 4) ≤ p ≤ (-3 / 2). Every numerical bound is imported from a separate,
kernel-checked leaf module. The positive scaling identity is proved below. -/

noncomputable section
namespace HarmonicMeasure.Scalar
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem negative_1_left : ∀ g ∈ Set.Icc (99 / 1000 : ℝ) 1,
    (1 / 20000 : ℝ) ≤ poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-7 / 4) := by
  intro g hg
  have hg0 : 0 < g := by linarith [hg.1]
  have hn := bound_1_0 g hg
  have he : (32571 / 3312500 : ℝ) + ((35363 / 32000) - (1 / 20000 : ℝ)) * g +
        (-11351 / 32000) * g ^ 2 + (-343 / 512) * g ^ 3 +
        ((693 / 2000) * g + (49 / 32) * g ^ 2) * Real.log g =
      g * (poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-7 / 4) - (1 / 20000 : ℝ)) := by
    simp only [poly, deriv, coeffA, coeffB, coeffC, coeffD, tau, slope, target]
    field_simp [ne_of_gt hg0] <;> ring
  rw [he] at hn
  by_contra hc
  have hf : poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-7 / 4) - (1 / 20000 : ℝ) < 0 :=
    sub_neg.mpr (lt_of_not_ge hc)
  exact (not_lt_of_ge hn) (mul_neg_of_pos_of_neg hg0 hf)


theorem negative_1_innerLeft : ∀ g ∈ Set.Icc (99 / 1000 : ℝ) 1,
    (1 / 20000 : ℝ) ≤ poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-7 / 4) + (1 / 4 : ℝ) * deriv (coeffB g) (coeffC g) (coeffD g) (-7 / 4) / 3 := by
  intro g hg
  have hg0 : 0 < g := by linarith [hg.1]
  have hn := bound_1_1 g hg
  have he : (32571 / 3312500 : ℝ) + ((99439 / 96000) - (1 / 20000 : ℝ)) * g +
        (-37667 / 96000) * g ^ 2 + (-147 / 256) * g ^ 3 +
        ((33 / 100) * g + (133 / 96) * g ^ 2) * Real.log g =
      g * (poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-7 / 4) + (1 / 4 : ℝ) * deriv (coeffB g) (coeffC g) (coeffD g) (-7 / 4) / 3 - (1 / 20000 : ℝ)) := by
    simp only [poly, deriv, coeffA, coeffB, coeffC, coeffD, tau, slope, target]
    field_simp [ne_of_gt hg0] <;> ring
  rw [he] at hn
  by_contra hc
  have hf : poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-7 / 4) + (1 / 4 : ℝ) * deriv (coeffB g) (coeffC g) (coeffD g) (-7 / 4) / 3 - (1 / 20000 : ℝ) < 0 :=
    sub_neg.mpr (lt_of_not_ge hc)
  exact (not_lt_of_ge hn) (mul_neg_of_pos_of_neg hg0 hf)


theorem negative_1_innerRight : ∀ g ∈ Set.Icc (99 / 1000 : ℝ) 1,
    (1 / 20000 : ℝ) ≤ poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-3 / 2) - (1 / 4 : ℝ) * deriv (coeffB g) (coeffC g) (coeffD g) (-3 / 2) / 3 := by
  intro g hg
  have hg0 : 0 < g := by linarith [hg.1]
  have hn := bound_1_2 g hg
  have he : (32571 / 3312500 : ℝ) + ((11611 / 12000) - (1 / 20000 : ℝ)) * g +
        (-997 / 2400) * g ^ 2 + (-63 / 128) * g ^ 3 +
        ((627 / 2000) * g + (5 / 4) * g ^ 2) * Real.log g =
      g * (poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-3 / 2) - (1 / 4 : ℝ) * deriv (coeffB g) (coeffC g) (coeffD g) (-3 / 2) / 3 - (1 / 20000 : ℝ)) := by
    simp only [poly, deriv, coeffA, coeffB, coeffC, coeffD, tau, slope, target]
    field_simp [ne_of_gt hg0] <;> ring
  rw [he] at hn
  by_contra hc
  have hf : poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-3 / 2) - (1 / 4 : ℝ) * deriv (coeffB g) (coeffC g) (coeffD g) (-3 / 2) / 3 - (1 / 20000 : ℝ) < 0 :=
    sub_neg.mpr (lt_of_not_ge hc)
  exact (not_lt_of_ge hn) (mul_neg_of_pos_of_neg hg0 hf)


theorem negative_1_right : ∀ g ∈ Set.Icc (99 / 1000 : ℝ) 1,
    (1 / 20000 : ℝ) ≤ poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-3 / 2) := by
  intro g hg
  have hg0 : 0 < g := by linarith [hg.1]
  have hn := bound_1_3 g hg
  have he : (32571 / 3312500 : ℝ) + ((7203 / 8000) - (1 / 20000 : ℝ)) * g +
        (-3391 / 8000) * g ^ 2 + (-27 / 64) * g ^ 3 +
        ((297 / 1000) * g + (9 / 8) * g ^ 2) * Real.log g =
      g * (poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-3 / 2) - (1 / 20000 : ℝ)) := by
    simp only [poly, deriv, coeffA, coeffB, coeffC, coeffD, tau, slope, target]
    field_simp [ne_of_gt hg0] <;> ring
  rw [he] at hn
  by_contra hc
  have hf : poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-3 / 2) - (1 / 20000 : ℝ) < 0 :=
    sub_neg.mpr (lt_of_not_ge hc)
  exact (not_lt_of_ge hn) (mul_neg_of_pos_of_neg hg0 hf)


end HarmonicMeasure.Scalar
