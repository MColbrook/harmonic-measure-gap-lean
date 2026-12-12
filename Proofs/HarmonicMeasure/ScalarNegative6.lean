module

public import HarmonicMeasure.ScalarLarge
public import HarmonicMeasure.ScalarBound60
public import HarmonicMeasure.ScalarBound61
public import HarmonicMeasure.ScalarBound62
public import HarmonicMeasure.ScalarBound63

@[expose] public section


/-! Algebraic reconstruction of the four Bernstein coefficients on
(-1 / 2) ≤ p ≤ (-1 / 4). Every numerical bound is imported from a separate,
kernel-checked leaf module. The positive scaling identity is proved below. -/

noncomputable section
namespace HarmonicMeasure.Scalar
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem negative_6_left : ∀ g ∈ Set.Icc (99 / 1000 : ℝ) 1,
    (1 / 20000 : ℝ) ≤ poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-1 / 2) := by
  intro g hg
  have hg0 : 0 < g := by linarith [hg.1]
  have hn := bound_6_0 g hg
  have he : (32571 / 3312500 : ℝ) + ((1147 / 8000) - (1 / 20000 : ℝ)) * g +
        (1401 / 8000) * g ^ 2 + (-1 / 64) * g ^ 3 +
        ((99 / 1000) * g + (1 / 8) * g ^ 2) * Real.log g =
      g * (poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-1 / 2) - (1 / 20000 : ℝ)) := by
    simp only [poly, deriv, coeffA, coeffB, coeffC, coeffD, tau, slope, target]
    field_simp [ne_of_gt hg0] <;> ring
  rw [he] at hn
  by_contra hc
  have hf : poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-1 / 2) - (1 / 20000 : ℝ) < 0 :=
    sub_neg.mpr (lt_of_not_ge hc)
  exact (not_lt_of_ge hn) (mul_neg_of_pos_of_neg hg0 hf)


theorem negative_6_innerLeft : ∀ g ∈ Set.Icc (99 / 1000 : ℝ) 1,
    (1 / 20000 : ℝ) ≤ poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-1 / 2) + (1 / 4 : ℝ) * deriv (coeffB g) (coeffC g) (coeffD g) (-1 / 2) / 3 := by
  intro g hg
  have hg0 : 0 < g := by linarith [hg.1]
  have hn := bound_6_1 g hg
  have he : (32571 / 3312500 : ℝ) + ((1013 / 12000) - (1 / 20000 : ℝ)) * g +
        (3401 / 12000) * g ^ 2 + (-1 / 128) * g ^ 3 +
        ((33 / 400) * g + (1 / 12) * g ^ 2) * Real.log g =
      g * (poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-1 / 2) + (1 / 4 : ℝ) * deriv (coeffB g) (coeffC g) (coeffD g) (-1 / 2) / 3 - (1 / 20000 : ℝ)) := by
    simp only [poly, deriv, coeffA, coeffB, coeffC, coeffD, tau, slope, target]
    field_simp [ne_of_gt hg0] <;> ring
  rw [he] at hn
  by_contra hc
  have hf : poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-1 / 2) + (1 / 4 : ℝ) * deriv (coeffB g) (coeffC g) (coeffD g) (-1 / 2) / 3 - (1 / 20000 : ℝ) < 0 :=
    sub_neg.mpr (lt_of_not_ge hc)
  exact (not_lt_of_ge hn) (mul_neg_of_pos_of_neg hg0 hf)


theorem negative_6_innerRight : ∀ g ∈ Set.Icc (99 / 1000 : ℝ) 1,
    (1 / 20000 : ℝ) ≤ poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-1 / 4) - (1 / 4 : ℝ) * deriv (coeffB g) (coeffC g) (coeffD g) (-1 / 4) / 3 := by
  intro g hg
  have hg0 : 0 < g := by linarith [hg.1]
  have hn := bound_6_2 g hg
  have he : (32571 / 3312500 : ℝ) + ((2543 / 96000) - (1 / 20000 : ℝ)) * g +
        (7801 / 19200) * g ^ 2 + (-1 / 256) * g ^ 3 +
        ((33 / 500) * g + (5 / 96) * g ^ 2) * Real.log g =
      g * (poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-1 / 4) - (1 / 4 : ℝ) * deriv (coeffB g) (coeffC g) (coeffD g) (-1 / 4) / 3 - (1 / 20000 : ℝ)) := by
    simp only [poly, deriv, coeffA, coeffB, coeffC, coeffD, tau, slope, target]
    field_simp [ne_of_gt hg0] <;> ring
  rw [he] at hn
  by_contra hc
  have hf : poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-1 / 4) - (1 / 4 : ℝ) * deriv (coeffB g) (coeffC g) (coeffD g) (-1 / 4) / 3 - (1 / 20000 : ℝ) < 0 :=
    sub_neg.mpr (lt_of_not_ge hc)
  exact (not_lt_of_ge hn) (mul_neg_of_pos_of_neg hg0 hf)


theorem negative_6_right : ∀ g ∈ Set.Icc (99 / 1000 : ℝ) 1,
    (1 / 20000 : ℝ) ≤ poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-1 / 4) := by
  intro g hg
  have hg0 : 0 < g := by linarith [hg.1]
  have hn := bound_6_3 g hg
  have he : (32571 / 3312500 : ℝ) + ((-973 / 32000) - (1 / 20000 : ℝ)) * g +
        (17401 / 32000) * g ^ 2 + (-1 / 512) * g ^ 3 +
        ((99 / 2000) * g + (1 / 32) * g ^ 2) * Real.log g =
      g * (poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-1 / 4) - (1 / 20000 : ℝ)) := by
    simp only [poly, deriv, coeffA, coeffB, coeffC, coeffD, tau, slope, target]
    field_simp [ne_of_gt hg0] <;> ring
  rw [he] at hn
  by_contra hc
  have hf : poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-1 / 4) - (1 / 20000 : ℝ) < 0 :=
    sub_neg.mpr (lt_of_not_ge hc)
  exact (not_lt_of_ge hn) (mul_neg_of_pos_of_neg hg0 hf)


end HarmonicMeasure.Scalar
