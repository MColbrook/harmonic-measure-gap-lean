module

public import OpeningIntegralLower

@[expose] public section


/-! Exact finite-opening error integrals. These use Mathlib's kernel-checked
real-power integrals (Benjamin Davidson, Apache2.0), not numerical execution. -/
noncomputable section
open Filter MeasureTheory Set Real
open scoped Topology Interval
namespace HarmonicMeasure.Analytic

theorem rpow_neg_three_halves {x : ℝ} (hx : 0<x) :
    x^(-(3 : ℝ)/2)=1/(x*Real.sqrt x) := by
  have he : (-(3 : ℝ)/2)=-(1+(1/2 : ℝ)) := by ring
  rw [he,Real.rpow_neg hx.le,Real.rpow_add hx,Real.rpow_one,←Real.sqrt_eq_rpow,one_div]

theorem opening_sqrt_error_integral {T : ℝ} (hT : 1≤T) :
    (∫ α in (1 : ℝ)..T,1/(α*Real.sqrt α))=2-2/Real.sqrt T := by
  have hTp : 0<T := lt_of_lt_of_le zero_lt_one hT
  have h := integral_rpow (a := (1 : ℝ)) (b := T) (r := (-(3 : ℝ)/2))
    (Or.inr ⟨by norm_num,notMem_uIcc_of_lt zero_lt_one hTp⟩)
  have he : (-(3 : ℝ)/2)+1=-(1/2 : ℝ) := by ring
  rw [he,Real.one_rpow,Real.rpow_neg hTp.le,←Real.sqrt_eq_rpow] at h
  calc
    _ = ∫ α in (1 : ℝ)..T,α^(-(3 : ℝ)/2) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hT
      intro α hα
      exact (rpow_neg_three_halves (lt_trans zero_lt_one hα.1)).symm
    _ = _ := by rw [h];ring

theorem opening_square_error_integral {T : ℝ} (hT : 1≤T) :
    (∫ α in (1 : ℝ)..T,1/α^2)=1-T⁻¹ := by
  have hTp : 0<T := lt_of_lt_of_le zero_lt_one hT
  calc
    _ = ∫ α in (1 : ℝ)..T,α^(-2 : ℝ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hT
      intro α hα
      have hp : 0<α := lt_trans zero_lt_one hα.1
      change 1/α^2=α^(-2 : ℝ)
      rw [Real.rpow_neg hp.le,Real.rpow_two,one_div]
    _ = _ := by simpa only [inv_one] using inverse_square_rpow_integral zero_lt_one hTp

theorem opening_error_integrability_and_bounds {T : ℝ} (hT : 1≤T) :
    IntegrableOn (fun α : ℝ => α⁻¹) (Icc 1 T) ∧
      IntegrableOn (fun α : ℝ => 1/(α*Real.sqrt α)) (Icc 1 T) ∧
      IntegrableOn (fun α : ℝ => 1/α^2) (Icc 1 T) ∧
      (∫ α in Icc (1 : ℝ) T,α⁻¹)=Real.log T ∧
      (∫ α in Icc (1 : ℝ) T,1/(α*Real.sqrt α))≤2 ∧
      (∫ α in Icc (1 : ℝ) T,1/α^2)≤1 := by
  have hTp : 0<T := lt_of_lt_of_le zero_lt_one hT
  have hαp (α : ℝ) (hα : α∈Icc (1 : ℝ) T) : 0<α := lt_of_lt_of_le zero_lt_one hα.1
  have hi1 : IntegrableOn (fun α : ℝ => α⁻¹) (Icc 1 T) :=
    (continuousOn_id.inv₀ (fun α hα => (hαp α hα).ne')).integrableOn_Icc
  have hi2 : IntegrableOn (fun α : ℝ => 1/(α*Real.sqrt α)) (Icc 1 T) :=
    (continuousOn_const.div (continuousOn_id.mul Real.continuous_sqrt.continuousOn)
      (fun α hα => mul_ne_zero (hαp α hα).ne' (Real.sqrt_pos.mpr (hαp α hα)).ne')).integrableOn_Icc
  have hi3 : IntegrableOn (fun α : ℝ => 1/α^2) (Icc 1 T) :=
    (continuousOn_const.div (continuousOn_id.pow 2) (fun α hα => pow_ne_zero 2 (hαp α hα).ne')).integrableOn_Icc
  have heq (F : ℝ → ℝ) : (∫ α in Icc (1 : ℝ) T,F α)=∫ α in (1 : ℝ)..T,F α := by
    rw [intervalIntegral.integral_of_le hT,integral_Icc_eq_integral_Ioc]
  refine ⟨hi1,hi2,hi3,?_,?_,?_⟩
  · rw [heq,integral_inv_of_pos zero_lt_one hTp,div_one]
  · rw [heq,opening_sqrt_error_integral hT]
    exact sub_le_self _ (div_nonneg (by norm_num) (Real.sqrt_nonneg _))
  · rw [heq,opening_square_error_integral hT]
    exact sub_le_self _ (inv_nonneg.mpr hTp.le)

end HarmonicMeasure.Analytic
