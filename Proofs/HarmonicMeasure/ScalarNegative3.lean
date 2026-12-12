module

public import HarmonicMeasure.ScalarLarge
public import HarmonicMeasure.ScalarBound30
public import HarmonicMeasure.ScalarBound31
public import HarmonicMeasure.ScalarBound32
public import HarmonicMeasure.ScalarBound33

@[expose] public section


/-! Algebraic reconstruction of the four Bernstein coefficients on
(-5 / 4) ≤ p ≤ (-1). Every numerical bound is imported from a separate,
kernel-checked leaf module. The positive scaling identity is proved below. -/

noncomputable section
namespace HarmonicMeasure.Scalar
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem negative_3_left : ∀ g ∈ Set.Icc (99 / 1000 : ℝ) 1,
    (1 / 20000 : ℝ) ≤ poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-5 / 4) := by
  intro g hg
  have hg0 : 0 < g := by linarith [hg.1]
  have hn := bound_3_0 g hg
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


theorem negative_3_innerLeft : ∀ g ∈ Set.Icc (99 / 1000 : ℝ) 1,
    (1 / 20000 : ℝ) ≤ poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-5 / 4) + (1 / 4 : ℝ) * deriv (coeffB g) (coeffC g) (coeffD g) (-5 / 4) / 3 := by
  intro g hg
  have hg0 : 0 < g := by linarith [hg.1]
  have hn := bound_3_1 g hg
  have he : (32571 / 3312500 : ℝ) + ((61123 / 96000) - (1 / 20000 : ℝ)) * g +
        (-7387 / 19200) * g ^ 2 + (-25 / 128) * g ^ 3 +
        ((231 / 1000) * g + (65 / 96) * g ^ 2) * Real.log g =
      g * (poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-5 / 4) + (1 / 4 : ℝ) * deriv (coeffB g) (coeffC g) (coeffD g) (-5 / 4) / 3 - (1 / 20000 : ℝ)) := by
    simp only [poly, deriv, coeffA, coeffB, coeffC, coeffD, tau, slope, target]
    field_simp [ne_of_gt hg0] <;> ring
  rw [he] at hn
  by_contra hc
  have hf : poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-5 / 4) + (1 / 4 : ℝ) * deriv (coeffB g) (coeffC g) (coeffD g) (-5 / 4) / 3 - (1 / 20000 : ℝ) < 0 :=
    sub_neg.mpr (lt_of_not_ge hc)
  exact (not_lt_of_ge hn) (mul_neg_of_pos_of_neg hg0 hf)


theorem negative_3_innerRight : ∀ g ∈ Set.Icc (99 / 1000 : ℝ) 1,
    (1 / 20000 : ℝ) ≤ poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-1) - (1 / 4 : ℝ) * deriv (coeffB g) (coeffC g) (coeffD g) (-1) / 3 := by
  intro g hg
  have hg0 : 0 < g := by linarith [hg.1]
  have hn := bound_3_2 g hg
  have he : (32571 / 3312500 : ℝ) + ((6871 / 12000) - (1 / 20000 : ℝ)) * g +
        (-4193 / 12000) * g ^ 2 + (-5 / 32) * g ^ 3 +
        ((429 / 2000) * g + (7 / 12) * g ^ 2) * Real.log g =
      g * (poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-1) - (1 / 4 : ℝ) * deriv (coeffB g) (coeffC g) (coeffD g) (-1) / 3 - (1 / 20000 : ℝ)) := by
    simp only [poly, deriv, coeffA, coeffB, coeffC, coeffD, tau, slope, target]
    field_simp [ne_of_gt hg0] <;> ring
  rw [he] at hn
  by_contra hc
  have hf : poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-1) - (1 / 4 : ℝ) * deriv (coeffB g) (coeffC g) (coeffD g) (-1) / 3 - (1 / 20000 : ℝ) < 0 :=
    sub_neg.mpr (lt_of_not_ge hc)
  exact (not_lt_of_ge hn) (mul_neg_of_pos_of_neg hg0 hf)


theorem negative_3_right : ∀ g ∈ Set.Icc (99 / 1000 : ℝ) 1,
    (1 / 20000 : ℝ) ≤ poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) (-1) := by
  intro g hg
  have hg0 : 0 < g := by linarith [hg.1]
  have hn := bound_3_3 g hg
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


end HarmonicMeasure.Scalar
