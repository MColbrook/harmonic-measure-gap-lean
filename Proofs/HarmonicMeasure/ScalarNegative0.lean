module

public import HarmonicMeasure.ScalarLarge
public import HarmonicMeasure.ScalarBound00
public import HarmonicMeasure.ScalarBound01
public import HarmonicMeasure.ScalarBound02
public import HarmonicMeasure.ScalarBound03

@[expose] public section


/-! Algebraic reconstruction of the four Bernstein coefficients on
(-2) ≤ p ≤ (-7 / 4). Every numerical bound is imported from a separate,
kernel-checked leaf module. The positive scaling identity is proved below. -/

noncomputable section
namespace HarmonicMeasure.Scalar
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem negative_0_left : ∀ g ∈ Set.Icc (99 / 1000 : ℝ) 1,
    (1 / 20000 : ℝ) ≤ poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-2) := by
  intro g hg
  have hg0 : 0 < g := by linarith [hg.1]
  have hn := bound_0_0 g hg
  have he : (32571 / 3312500 : ℝ) + ((329 / 250) - (1 / 20000 : ℝ)) * g +
        (-99 / 500) * g ^ 2 + (-1) * g ^ 3 +
        ((99 / 250) * g + (2) * g ^ 2) * Real.log g =
      g * (poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-2) - (1 / 20000 : ℝ)) := by
    simp only [poly, deriv, coeffA, coeffB, coeffC, coeffD, tau, slope, target]
    field_simp [ne_of_gt hg0] <;> ring
  rw [he] at hn
  by_contra hc
  have hf : poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-2) - (1 / 20000 : ℝ) < 0 :=
    sub_neg.mpr (lt_of_not_ge hc)
  exact (not_lt_of_ge hn) (mul_neg_of_pos_of_neg hg0 hf)


theorem negative_0_innerLeft : ∀ g ∈ Set.Icc (99 / 1000 : ℝ) 1,
    (1 / 20000 : ℝ) ≤ poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-2) + (1 / 4 : ℝ) * deriv (coeffB g) (coeffC g) (coeffD g) (-2) / 3 := by
  intro g hg
  have hg0 : 0 < g := by linarith [hg.1]
  have hn := bound_0_1 g hg
  have he : (32571 / 3312500 : ℝ) + ((1867 / 1500) - (1 / 20000 : ℝ)) * g +
        (-1589 / 6000) * g ^ 2 + (-7 / 8) * g ^ 3 +
        ((759 / 2000) * g + (11 / 6) * g ^ 2) * Real.log g =
      g * (poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-2) + (1 / 4 : ℝ) * deriv (coeffB g) (coeffC g) (coeffD g) (-2) / 3 - (1 / 20000 : ℝ)) := by
    simp only [poly, deriv, coeffA, coeffB, coeffC, coeffD, tau, slope, target]
    field_simp [ne_of_gt hg0] <;> ring
  rw [he] at hn
  by_contra hc
  have hf : poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-2) + (1 / 4 : ℝ) * deriv (coeffB g) (coeffC g) (coeffD g) (-2) / 3 - (1 / 20000 : ℝ) < 0 :=
    sub_neg.mpr (lt_of_not_ge hc)
  exact (not_lt_of_ge hn) (mul_neg_of_pos_of_neg hg0 hf)


theorem negative_0_innerRight : ∀ g ∈ Set.Icc (99 / 1000 : ℝ) 1,
    (1 / 20000 : ℝ) ≤ poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-7 / 4) - (1 / 4 : ℝ) * deriv (coeffB g) (coeffC g) (coeffD g) (-7 / 4) / 3 := by
  intro g hg
  have hg0 : 0 < g := by linarith [hg.1]
  have hn := bound_0_2 g hg
  have he : (32571 / 3312500 : ℝ) + ((112739 / 96000) - (1 / 20000 : ℝ)) * g +
        (-30439 / 96000) * g ^ 2 + (-49 / 64) * g ^ 3 +
        ((363 / 1000) * g + (161 / 96) * g ^ 2) * Real.log g =
      g * (poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-7 / 4) - (1 / 4 : ℝ) * deriv (coeffB g) (coeffC g) (coeffD g) (-7 / 4) / 3 - (1 / 20000 : ℝ)) := by
    simp only [poly, deriv, coeffA, coeffB, coeffC, coeffD, tau, slope, target]
    field_simp [ne_of_gt hg0] <;> ring
  rw [he] at hn
  by_contra hc
  have hf : poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-7 / 4) - (1 / 4 : ℝ) * deriv (coeffB g) (coeffC g) (coeffD g) (-7 / 4) / 3 - (1 / 20000 : ℝ) < 0 :=
    sub_neg.mpr (lt_of_not_ge hc)
  exact (not_lt_of_ge hn) (mul_neg_of_pos_of_neg hg0 hf)


theorem negative_0_right : ∀ g ∈ Set.Icc (99 / 1000 : ℝ) 1,
    (1 / 20000 : ℝ) ≤ poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-7 / 4) := by
  intro g hg
  have hg0 : 0 < g := by linarith [hg.1]
  have hn := bound_0_3 g hg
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


end HarmonicMeasure.Scalar
