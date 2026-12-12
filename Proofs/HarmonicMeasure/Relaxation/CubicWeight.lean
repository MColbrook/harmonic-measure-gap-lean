module

public import HarmonicMeasure.Relaxation.Defs

@[expose] public section

set_option backward.privateInPublic true


noncomputable section
open Set MeasureTheory intervalIntegral
set_option autoImplicit false

namespace HarmonicMeasure.Relaxation

private theorem tau_positive : 0 < Scalar.tau := by norm_num [Scalar.tau]
private theorem tau_le_two : Scalar.tau ≤ 2 := by norm_num [Scalar.tau]

theorem cubicWeight_nonnegative (z : ℝ) : 0 ≤ Scalar.weight z := by
  unfold Scalar.weight
  split_ifs with hz
  · norm_num
  · exact div_nonneg tau_positive.le (tau_positive.trans (lt_of_not_ge hz)).le

theorem cubicWeight_le_one (z : ℝ) : Scalar.weight z ≤ 1 := by
  unfold Scalar.weight
  split_ifs with hz
  · rfl
  · exact (div_le_one (by linarith [tau_positive] : 0 < z)).mpr (le_of_lt (lt_of_not_ge hz))

private theorem cubicWeight_lipschitz_ordered (x y : ℝ) (hxy : x ≤ y) :
    |Scalar.weight x-Scalar.weight y| ≤ (1/Scalar.tau)*|x-y| := by
  by_cases hy : y ≤ Scalar.tau
  · have hx : x ≤ Scalar.tau := hxy.trans hy
    simp only [Scalar.weight, if_pos hx, if_pos hy, sub_self, abs_zero]
    exact mul_nonneg (one_div_nonneg.mpr tau_positive.le) (abs_nonneg (x-y))
  · have hy' : Scalar.tau < y := lt_of_not_ge hy
    have hy0 : 0 < y := tau_positive.trans hy'
    by_cases hx : x ≤ Scalar.tau
    · have hdiff : 0 ≤ 1-Scalar.tau/y := by
        have hr : Scalar.tau/y ≤ 1 := (div_le_one hy0).mpr hy'.le
        linarith
      simp only [Scalar.weight, if_pos hx, if_neg hy, abs_of_nonneg hdiff,
        abs_of_nonpos (by linarith : x-y ≤ 0)]
      have hidentity : 1-Scalar.tau/y = (y-Scalar.tau)/y := by field_simp <;> ring
      rw [hidentity]
      have hquot : (y-Scalar.tau)/y ≤ (y-x)/Scalar.tau := by
        apply (div_le_div_iff₀ hy0 tau_positive).mpr
        nlinarith [mul_nonneg (by linarith : 0 ≤ Scalar.tau-x) hy0.le,
          sq_nonneg (y-Scalar.tau)]
      convert hquot using 1 <;> ring
    · have hx' : Scalar.tau < x := lt_of_not_ge hx
      have hx0 : 0 < x := tau_positive.trans hx'
      have hdiff : 0 ≤ Scalar.tau/x-Scalar.tau/y := by
        have hquot := div_le_div_of_nonneg_left tau_positive.le hx0 hxy
        linarith
      simp only [Scalar.weight, if_neg hx, if_neg hy, abs_of_nonneg hdiff,
        abs_of_nonpos (by linarith : x-y ≤ 0)]
      have hidentity : Scalar.tau/x-Scalar.tau/y = Scalar.tau*(y-x)/(x*y) := by
        field_simp
        <;> ring
      rw [hidentity]
      have hden : 0 < x*y := mul_pos hx0 hy0
      have hprod : Scalar.tau*Scalar.tau ≤ x*y :=
        mul_le_mul hx'.le hy'.le tau_positive.le hx0.le
      have hquot : Scalar.tau*(y-x)/(x*y) ≤ (y-x)/Scalar.tau := by
        apply (div_le_div_iff₀ hden tau_positive).mpr
        nlinarith [mul_nonneg (by linarith : 0 ≤ x*y-Scalar.tau*Scalar.tau)
          (by linarith : 0 ≤ y-x)]
      convert hquot using 1 <;> ring

theorem cubicWeight_lipschitz :
    LipschitzWith (⟨1/Scalar.tau, one_div_nonneg.mpr tau_positive.le⟩ : NNReal) Scalar.weight := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  rw [Real.dist_eq, Real.dist_eq]
  change |Scalar.weight x-Scalar.weight y| ≤ (1/Scalar.tau)*|x-y|
  rcases le_total x y with hxy | hyx
  · exact cubicWeight_lipschitz_ordered x y hxy
  · simpa only [abs_sub_comm] using cubicWeight_lipschitz_ordered y x hyx

theorem cubicWeight_gamma (z : ℝ) : z*Scalar.weight z = min z Scalar.tau := by
  by_cases hz : z ≤ Scalar.tau
  · simp [Scalar.weight, hz, min_eq_left hz]
  · have hz' : Scalar.tau ≤ z := le_of_lt (lt_of_not_ge hz)
    have hz0 : z ≠ 0 := ne_of_gt (tau_positive.trans (lt_of_not_ge hz))
    simp only [Scalar.weight, if_neg hz, min_eq_right hz']
    field_simp

theorem cubicWeight_piecewiseC1 : PiecewiseC1 Scalar.weight := by
  have hlower : ContDiffOn ℝ 1 Scalar.weight (Icc (0 : ℝ) Scalar.tau) := by
    apply (contDiffOn_const (c := (1 : ℝ))).congr
    intro z hz
    simp [Scalar.weight, hz.2]
  have hupper : ContDiffOn ℝ 1 Scalar.weight (Icc Scalar.tau (2 : ℝ)) := by
    have hquot : ContDiffOn ℝ 1 (fun z : ℝ => Scalar.tau/z) (Icc Scalar.tau 2) :=
      contDiffOn_const.div contDiffOn_id (fun z hz => ne_of_gt (tau_positive.trans_le hz.1))
    apply hquot.congr
    intro z hz
    by_cases hzt : z ≤ Scalar.tau
    · have heq : z = Scalar.tau := le_antisymm hzt hz.1
      subst z
      simp [Scalar.weight, ne_of_gt tau_positive]
    · simp [Scalar.weight, hzt]
  refine ⟨{(0, Scalar.tau), (Scalar.tau, 2)}, ?_, ?_, ?_⟩
  · intro I hI
    simp only [Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl
    · exact Icc_subset_Icc le_rfl tau_le_two
    · exact Icc_subset_Icc tau_positive.le le_rfl
  · intro z hz
    by_cases hzt : z ≤ Scalar.tau
    · exact ⟨(0, Scalar.tau), by simp, hz.1, hzt⟩
    · exact ⟨(Scalar.tau, 2), by simp, (lt_of_not_ge hzt).le, hz.2⟩
  · intro I hI
    simp only [Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl
    · exact hlower
    · exact hupper

theorem cubicWeight_isWeight : IsWeight Scalar.weight := by
  refine ⟨fun z _ => cubicWeight_nonnegative z,
    ⟨_, cubicWeight_lipschitz.lipschitzOnWith⟩, cubicWeight_piecewiseC1, ?_⟩
  intro x _ y _ hxy
  change x*Scalar.weight x ≤ y*Scalar.weight y
  rw [cubicWeight_gamma, cubicWeight_gamma]
  exact min_le_min hxy le_rfl


end HarmonicMeasure.Relaxation
