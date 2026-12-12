module

public import HarmonicMeasure.ScalarLarge
public import HarmonicMeasure.ScalarBound70
public import HarmonicMeasure.ScalarBound71
public import HarmonicMeasure.ScalarBound72
public import HarmonicMeasure.ScalarBound73

@[expose] public section


/-! Algebraic reconstruction of the four Bernstein coefficients on
(-1 / 4) ≤ p ≤ (0). Every numerical bound is imported from a separate,
kernel-checked leaf module. The positive scaling identity is proved below. -/

noncomputable section
namespace HarmonicMeasure.Scalar
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem negative_7_left : ∀ g ∈ Set.Icc (99 / 1000 : ℝ) 1,
    (1 / 20000 : ℝ) ≤ poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-1 / 4) := by
  intro g hg
  have hg0 : 0 < g := by linarith [hg.1]
  have hn := bound_7_0 g hg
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


theorem negative_7_innerLeft : ∀ g ∈ Set.Icc (99 / 1000 : ℝ) 1,
    (1 / 20000 : ℝ) ≤ poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-1 / 4) + (1 / 4 : ℝ) * deriv (coeffB g) (coeffC g) (coeffD g) (-1 / 4) / 3 := by
  intro g hg
  have hg0 : 0 < g := by linarith [hg.1]
  have hn := bound_7_1 g hg
  have he : (32571 / 3312500 : ℝ) + ((-8381 / 96000) - (1 / 20000 : ℝ)) * g +
        (65401 / 96000) * g ^ 2 + (0) * g ^ 3 +
        ((33 / 1000) * g + (1 / 96) * g ^ 2) * Real.log g =
      g * (poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-1 / 4) + (1 / 4 : ℝ) * deriv (coeffB g) (coeffC g) (coeffD g) (-1 / 4) / 3 - (1 / 20000 : ℝ)) := by
    simp only [poly, deriv, coeffA, coeffB, coeffC, coeffD, tau, slope, target]
    field_simp [ne_of_gt hg0] <;> ring
  rw [he] at hn
  by_contra hc
  have hf : poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-1 / 4) + (1 / 4 : ℝ) * deriv (coeffB g) (coeffC g) (coeffD g) (-1 / 4) / 3 - (1 / 20000 : ℝ) < 0 :=
    sub_neg.mpr (lt_of_not_ge hc)
  exact (not_lt_of_ge hn) (mul_neg_of_pos_of_neg hg0 hf)


theorem negative_7_innerRight : ∀ g ∈ Set.Icc (99 / 1000 : ℝ) 1,
    (1 / 20000 : ℝ) ≤ poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (0) - (1 / 4 : ℝ) * deriv (coeffB g) (coeffC g) (coeffD g) (0) / 3 := by
  intro g hg
  have hg0 : 0 < g := by linarith [hg.1]
  have hn := bound_7_2 g hg
  have he : (32571 / 3312500 : ℝ) + ((-859 / 6000) - (1 / 20000 : ℝ)) * g +
        (5 / 6) * g ^ 2 + (0) * g ^ 3 +
        ((33 / 2000) * g + (0) * g ^ 2) * Real.log g =
      g * (poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (0) - (1 / 4 : ℝ) * deriv (coeffB g) (coeffC g) (coeffD g) (0) / 3 - (1 / 20000 : ℝ)) := by
    simp only [poly, deriv, coeffA, coeffB, coeffC, coeffD, tau, slope, target]
    field_simp [ne_of_gt hg0] <;> ring
  rw [he] at hn
  by_contra hc
  have hf : poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (0) - (1 / 4 : ℝ) * deriv (coeffB g) (coeffC g) (coeffD g) (0) / 3 - (1 / 20000 : ℝ) < 0 :=
    sub_neg.mpr (lt_of_not_ge hc)
  exact (not_lt_of_ge hn) (mul_neg_of_pos_of_neg hg0 hf)


theorem negative_7_right : ∀ g ∈ Set.Icc (99 / 1000 : ℝ) 1,
    (1 / 20000 : ℝ) ≤ poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (0) := by
  intro g hg
  have hg0 : 0 < g := by linarith [hg.1]
  have hn := bound_7_3 g hg
  have he : (32571 / 3312500 : ℝ) + ((-99 / 500) - (1 / 20000 : ℝ)) * g +
        (1) * g ^ 2 + (0) * g ^ 3 +
        ((0) * g + (0) * g ^ 2) * Real.log g =
      g * (poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (0) - (1 / 20000 : ℝ)) := by
    simp only [poly, deriv, coeffA, coeffB, coeffC, coeffD, tau, slope, target]
    field_simp [ne_of_gt hg0] <;> ring
  rw [he] at hn
  by_contra hc
  have hf : poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (0) - (1 / 20000 : ℝ) < 0 :=
    sub_neg.mpr (lt_of_not_ge hc)
  exact (not_lt_of_ge hn) (mul_neg_of_pos_of_neg hg0 hf)


end HarmonicMeasure.Scalar
