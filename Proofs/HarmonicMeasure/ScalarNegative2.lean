module

public import HarmonicMeasure.ScalarLarge
public import HarmonicMeasure.ScalarBound20
public import HarmonicMeasure.ScalarBound21
public import HarmonicMeasure.ScalarBound22
public import HarmonicMeasure.ScalarBound23

@[expose] public section


/-! Algebraic reconstruction of the four Bernstein coefficients on
(-3 / 2) ≤ p ≤ (-5 / 4). Every numerical bound is imported from a separate,
kernel-checked leaf module. The positive scaling identity is proved below. -/

noncomputable section
namespace HarmonicMeasure.Scalar
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem negative_2_left : ∀ g ∈ Set.Icc (99 / 1000 : ℝ) 1,
    (1 / 20000 : ℝ) ≤ poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-3 / 2) := by
  intro g hg
  have hg0 : 0 < g := by linarith [hg.1]
  have hn := bound_2_0 g hg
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


theorem negative_2_innerLeft : ∀ g ∈ Set.Icc (99 / 1000 : ℝ) 1,
    (1 / 20000 : ℝ) ≤ poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-3 / 2) + (1 / 4 : ℝ) * deriv (coeffB g) (coeffC g) (coeffD g) (-3 / 2) / 3 := by
  intro g hg
  have hg0 : 0 < g := by linarith [hg.1]
  have hn := bound_2_1 g hg
  have he : (32571 / 3312500 : ℝ) + ((4999 / 6000) - (1 / 20000 : ℝ)) * g +
        (-1297 / 3000) * g ^ 2 + (-45 / 128) * g ^ 3 +
        ((561 / 2000) * g + (1) * g ^ 2) * Real.log g =
      g * (poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-3 / 2) + (1 / 4 : ℝ) * deriv (coeffB g) (coeffC g) (coeffD g) (-3 / 2) / 3 - (1 / 20000 : ℝ)) := by
    simp only [poly, deriv, coeffA, coeffB, coeffC, coeffD, tau, slope, target]
    field_simp [ne_of_gt hg0] <;> ring
  rw [he] at hn
  by_contra hc
  have hf : poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-3 / 2) + (1 / 4 : ℝ) * deriv (coeffB g) (coeffC g) (coeffD g) (-3 / 2) / 3 - (1 / 20000 : ℝ) < 0 :=
    sub_neg.mpr (lt_of_not_ge hc)
  exact (not_lt_of_ge hn) (mul_neg_of_pos_of_neg hg0 hf)


theorem negative_2_innerRight : ∀ g ∈ Set.Icc (99 / 1000 : ℝ) 1,
    (1 / 20000 : ℝ) ≤ poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-5 / 4) - (1 / 4 : ℝ) * deriv (coeffB g) (coeffC g) (coeffD g) (-5 / 4) / 3 := by
  intro g hg
  have hg0 : 0 < g := by linarith [hg.1]
  have hn := bound_2_2 g hg
  have he : (32571 / 3312500 : ℝ) + ((73631 / 96000) - (1 / 20000 : ℝ)) * g +
        (-8183 / 19200) * g ^ 2 + (-75 / 256) * g ^ 3 +
        ((33 / 125) * g + (85 / 96) * g ^ 2) * Real.log g =
      g * (poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-5 / 4) - (1 / 4 : ℝ) * deriv (coeffB g) (coeffC g) (coeffD g) (-5 / 4) / 3 - (1 / 20000 : ℝ)) := by
    simp only [poly, deriv, coeffA, coeffB, coeffC, coeffD, tau, slope, target]
    field_simp [ne_of_gt hg0] <;> ring
  rw [he] at hn
  by_contra hc
  have hf : poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-5 / 4) - (1 / 4 : ℝ) * deriv (coeffB g) (coeffC g) (coeffD g) (-5 / 4) / 3 - (1 / 20000 : ℝ) < 0 :=
    sub_neg.mpr (lt_of_not_ge hc)
  exact (not_lt_of_ge hn) (mul_neg_of_pos_of_neg hg0 hf)


theorem negative_2_right : ∀ g ∈ Set.Icc (99 / 1000 : ℝ) 1,
    (1 / 20000 : ℝ) ≤ poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-5 / 4) := by
  intro g hg
  have hg0 : 0 < g := by linarith [hg.1]
  have hn := bound_2_3 g hg
  have he : (32571 / 3312500 : ℝ) + ((22459 / 32000) - (1 / 20000 : ℝ)) * g +
        (-519 / 1280) * g ^ 2 + (-125 / 512) * g ^ 3 +
        ((99 / 400) * g + (25 / 32) * g ^ 2) * Real.log g =
      g * (poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-5 / 4) - (1 / 20000 : ℝ)) := by
    simp only [poly, deriv, coeffA, coeffB, coeffC, coeffD, tau, slope, target]
    field_simp [ne_of_gt hg0] <;> ring
  rw [he] at hn
  by_contra hc
  have hf : poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-5 / 4) - (1 / 20000 : ℝ) < 0 :=
    sub_neg.mpr (lt_of_not_ge hc)
  exact (not_lt_of_ge hn) (mul_neg_of_pos_of_neg hg0 hf)


end HarmonicMeasure.Scalar
