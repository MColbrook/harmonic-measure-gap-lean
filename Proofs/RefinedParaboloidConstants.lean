module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic

@[expose] public section


/-! A uniform algebraic bound for the full manuscript prop:parab parameter
family. This will let the stronger final dimension theorem imply the entire
earlier parametric conclusion. Exp bounds are existing Mathlib kernel proofs;
no numerical native execution is used. -/
noncomputable section
open Set
namespace HarmonicMeasure.Paper

def refinedOpeningA (m : ℕ) (u : ℝ) : ℝ := (1+u/(m : ℝ))^m

def refinedOpeningC (m : ℕ) (u : ℝ) : ℝ :=
  ((m : ℝ)+1)/(m : ℝ)*(refinedOpeningA m u-1)

def refinedOpeningTheta (m : ℕ) (u : ℝ) : ℝ := (1-u)*refinedOpeningA m u

def refinedOpeningGap (m : ℕ) (u : ℝ) : ℝ :=
  (refinedOpeningC m u+refinedOpeningTheta m u)/
    (1+refinedOpeningC m u+refinedOpeningTheta m u/2)

theorem exp_half_le_seven_fourths : Real.exp (1/2 : ℝ)≤7/4 := by
  have hSq : (Real.exp (1/2 : ℝ))^2=Real.exp 1 := by
    rw [pow_two,←Real.exp_add]
    norm_num
  nlinarith [Real.exp_one_lt_three,sq_nonneg (Real.exp (1/2 : ℝ)-7/4)]

theorem affine_exp_bound_on_unit {u : ℝ} (hu : 0≤u) (hu1 : u≤1) :
    (9/2-3*u)*Real.exp u≤11/2 := by
  have hCoeff : 0≤9/2-3*u := by linarith only [hu1]
  by_cases hh : u≤1/2
  · have hc := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (1/2 : ℝ))
      (show 0≤1-2*u by linarith) (show 0≤2*u by positivity) (show (1-2*u)+(2*u)=1 by ring)
    have he : (1-2*u) • (0 : ℝ)+(2*u) • (1/2 : ℝ)=u := by simp only [smul_eq_mul];ring
    rw [he] at hc
    simp only [smul_eq_mul,Real.exp_zero,mul_one] at hc
    have hb := mul_le_mul_of_nonneg_left exp_half_le_seven_fourths (show 0≤2*u by positivity)
    have hExp : Real.exp u≤1+(3/2)*u := by nlinarith only [hc,hb]
    have hp := mul_le_mul_of_nonneg_left hExp hCoeff
    nlinarith only [hp,sq_nonneg (u-5/12)]
  · have huHalf : 1/2≤u := (lt_of_not_ge hh).le
    have hc := convexOn_exp.2 (mem_univ (1/2 : ℝ)) (mem_univ (1 : ℝ))
      (show 0≤2-2*u by linarith) (show 0≤2*u-1 by linarith) (show (2-2*u)+(2*u-1)=1 by ring)
    have he : (2-2*u) • (1/2 : ℝ)+(2*u-1) • (1 : ℝ)=u := by simp only [smul_eq_mul];ring
    rw [he] at hc
    simp only [smul_eq_mul] at hc
    have hb := mul_le_mul_of_nonneg_left exp_half_le_seven_fourths (show 0≤2-2*u by linarith)
    have hb1 := mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le (show 0≤2*u-1 by linarith)
    have hExp : Real.exp u≤1/2+(5/2)*u := by nlinarith only [hc,hb,hb1]
    have hp := mul_le_mul_of_nonneg_left hExp hCoeff
    nlinarith only [hp,sq_nonneg (u-13/20)]

theorem refinedOpeningA_le_exp {m : ℕ} (hm : 2≤m) {u : ℝ} (hu : 0≤u) :
    1≤refinedOpeningA m u ∧ refinedOpeningA m u≤Real.exp u := by
  have hmR : 0<(m : ℝ) := by exact_mod_cast (show 0<m by omega)
  have hBase : 1≤1+u/(m : ℝ) := by linarith only [div_nonneg hu hmR.le]
  constructor
  · exact one_le_pow₀ hBase
  · have hAdd : 1+u/(m : ℝ)≤Real.exp (u/(m : ℝ)) := by
      simpa only [add_comm] using Real.add_one_le_exp (u/(m : ℝ))
    have hPow := pow_le_pow_left₀ (by linarith only [hBase] : 0≤1+u/(m : ℝ)) hAdd m
    have hMul : (m : ℝ)*(u/(m : ℝ))=u := by field_simp [hmR.ne']
    rw [←Real.exp_nat_mul,hMul] at hPow
    exact hPow

theorem refinedOpeningGap_le_four_fifths {m : ℕ} (hm : 2≤m)
    {u : ℝ} (hu : 0≤u) (hu1 : u≤1) :
    0≤refinedOpeningGap m u ∧ refinedOpeningGap m u≤4/5 := by
  have hmR : (2 : ℝ)≤m := by exact_mod_cast hm
  have hmPos : 0<(m : ℝ) := by linarith only [hmR]
  obtain ⟨hA1,hAExp⟩ := refinedOpeningA_le_exp hm hu
  have hA0 : 0≤refinedOpeningA m u := by linarith only [hA1]
  have hC0 : 0≤refinedOpeningC m u := by unfold refinedOpeningC;positivity
  have hTheta0 : 0≤refinedOpeningTheta m u :=
    mul_nonneg (sub_nonneg.mpr hu1) hA0
  have hFactor : ((m : ℝ)+1)/(m : ℝ)≤3/2 := by
    apply (div_le_iff₀ hmPos).mpr
    linarith only [hmR]
  have hC : refinedOpeningC m u≤(3/2)*(refinedOpeningA m u-1) :=
    mul_le_mul_of_nonneg_right hFactor (by linarith only [hA1])
  have hCoeff : 0≤9/2-3*u := by linarith only [hu1]
  have hAE := mul_le_mul_of_nonneg_left hAExp hCoeff
  have hExp := affine_exp_bound_on_unit hu hu1
  have hCombined : refinedOpeningC m u+3*refinedOpeningTheta m u≤4 := by
    dsimp only [refinedOpeningTheta]
    nlinarith only [hC,hAE,hExp]
  have hDen : 0<1+refinedOpeningC m u+refinedOpeningTheta m u/2 := by positivity
  constructor
  · exact div_nonneg (add_nonneg hC0 hTheta0) hDen.le
  · apply (div_le_iff₀ hDen).mpr
    nlinarith only [hCombined]


theorem exp_neg_two_lt_one_fifth : Real.exp (-2 : ℝ)<1/5 := by
  have he : (5/2 : ℝ)<Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hSq : Real.exp (2 : ℝ)=(Real.exp 1)^2 := by
    rw [pow_two,←Real.exp_add]
    norm_num
  rw [Real.exp_neg]
  rw [←one_div]
  apply (div_lt_iff₀ (Real.exp_pos (2 : ℝ))).mpr
  rw [hSq]
  nlinarith only [he,sq_nonneg (Real.exp 1-5/2)]

theorem refinedOpening_bound_of_exp_gap {m : ℕ} (hm : 2≤m)
    {u D a : ℝ} (hu : 0≤u) (hu1 : u≤1)
    (hD : D≤a-1+Real.exp (-2 : ℝ)) :
    D≤a-refinedOpeningGap m u := by
  have hGap := (refinedOpeningGap_le_four_fifths hm hu hu1).2
  have he := exp_neg_two_lt_one_fifth
  linarith only [hD,hGap,he]

end HarmonicMeasure.Paper
