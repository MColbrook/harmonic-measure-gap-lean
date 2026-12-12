module

public import HarmonicMeasure.ScalarLarge
public import HarmonicMeasure.ScalarBound40
public import HarmonicMeasure.ScalarBound41
public import HarmonicMeasure.ScalarBound42
public import HarmonicMeasure.ScalarBound43

@[expose] public section


/-! Algebraic reconstruction of the four Bernstein coefficients on
(-1) ≤ p ≤ (-3 / 4). Every numerical bound is imported from a separate,
kernel-checked leaf module. The positive scaling identity is proved below. -/

noncomputable section
namespace HarmonicMeasure.Scalar
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem negative_4_left : ∀ g ∈ Set.Icc (99 / 1000 : ℝ) 1,
    (1 / 20000 : ℝ) ≤ poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-1) := by
  intro g hg
  have hg0 : 0 < g := by linarith [hg.1]
  have hn := bound_4_0 g hg
  have he : (32571 / 3312500 : ℝ) + ((1019 / 2000) - (1 / 20000 : ℝ)) * g +
        (-599 / 2000) * g ^ 2 + (-1 / 8) * g ^ 3 +
        ((99 / 500) * g + (1 / 2) * g ^ 2) * Real.log g =
      g * (poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-1) - (1 / 20000 : ℝ)) := by
    simp only [poly, deriv, coeffA, coeffB, coeffC, coeffD, tau, slope, target]
    field_simp [ne_of_gt hg0] <;> ring
  rw [he] at hn
  by_contra hc
  have hf : poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-1) - (1 / 20000 : ℝ) < 0 :=
    sub_neg.mpr (lt_of_not_ge hc)
  exact (not_lt_of_ge hn) (mul_neg_of_pos_of_neg hg0 hf)


theorem negative_4_innerLeft : ∀ g ∈ Set.Icc (99 / 1000 : ℝ) 1,
    (1 / 20000 : ℝ) ≤ poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-1) + (1 / 4 : ℝ) * deriv (coeffB g) (coeffC g) (coeffD g) (-1) / 3 := by
  intro g hg
  have hg0 : 0 < g := by linarith [hg.1]
  have hn := bound_4_1 g hg
  have he : (32571 / 3312500 : ℝ) + ((5357 / 12000) - (1 / 20000 : ℝ)) * g +
        (-599 / 2400) * g ^ 2 + (-3 / 32) * g ^ 3 +
        ((363 / 2000) * g + (5 / 12) * g ^ 2) * Real.log g =
      g * (poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-1) + (1 / 4 : ℝ) * deriv (coeffB g) (coeffC g) (coeffD g) (-1) / 3 - (1 / 20000 : ℝ)) := by
    simp only [poly, deriv, coeffA, coeffB, coeffC, coeffD, tau, slope, target]
    field_simp [ne_of_gt hg0] <;> ring
  rw [he] at hn
  by_contra hc
  have hf : poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-1) + (1 / 4 : ℝ) * deriv (coeffB g) (coeffC g) (coeffD g) (-1) / 3 - (1 / 20000 : ℝ) < 0 :=
    sub_neg.mpr (lt_of_not_ge hc)
  exact (not_lt_of_ge hn) (mul_neg_of_pos_of_neg hg0 hf)


theorem negative_4_innerRight : ∀ g ∈ Set.Icc (99 / 1000 : ℝ) 1,
    (1 / 20000 : ℝ) ≤ poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-3 / 4) - (1 / 4 : ℝ) * deriv (coeffB g) (coeffC g) (coeffD g) (-3 / 4) / 3 := by
  intro g hg
  have hg0 : 0 < g := by linarith [hg.1]
  have hn := bound_4_2 g hg
  have he : (32571 / 3312500 : ℝ) + ((36899 / 96000) - (1 / 20000 : ℝ)) * g +
        (-17767 / 96000) * g ^ 2 + (-9 / 128) * g ^ 3 +
        ((33 / 200) * g + (11 / 32) * g ^ 2) * Real.log g =
      g * (poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-3 / 4) - (1 / 4 : ℝ) * deriv (coeffB g) (coeffC g) (coeffD g) (-3 / 4) / 3 - (1 / 20000 : ℝ)) := by
    simp only [poly, deriv, coeffA, coeffB, coeffC, coeffD, tau, slope, target]
    field_simp [ne_of_gt hg0] <;> ring
  rw [he] at hn
  by_contra hc
  have hf : poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-3 / 4) - (1 / 4 : ℝ) * deriv (coeffB g) (coeffC g) (coeffD g) (-3 / 4) / 3 - (1 / 20000 : ℝ) < 0 :=
    sub_neg.mpr (lt_of_not_ge hc)
  exact (not_lt_of_ge hn) (mul_neg_of_pos_of_neg hg0 hf)


theorem negative_4_right : ∀ g ∈ Set.Icc (99 / 1000 : ℝ) 1,
    (1 / 20000 : ℝ) ≤ poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-3 / 4) := by
  intro g hg
  have hg0 : 0 < g := by linarith [hg.1]
  have hn := bound_4_3 g hg
  have he : (32571 / 3312500 : ℝ) + ((10347 / 32000) - (1 / 20000 : ℝ)) * g +
        (-3391 / 32000) * g ^ 2 + (-27 / 512) * g ^ 3 +
        ((297 / 2000) * g + (9 / 32) * g ^ 2) * Real.log g =
      g * (poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-3 / 4) - (1 / 20000 : ℝ)) := by
    simp only [poly, deriv, coeffA, coeffB, coeffC, coeffD, tau, slope, target]
    field_simp [ne_of_gt hg0] <;> ring
  rw [he] at hn
  by_contra hc
  have hf : poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-3 / 4) - (1 / 20000 : ℝ) < 0 :=
    sub_neg.mpr (lt_of_not_ge hc)
  exact (not_lt_of_ge hn) (mul_neg_of_pos_of_neg hg0 hf)


end HarmonicMeasure.Scalar
