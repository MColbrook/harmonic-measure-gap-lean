module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic

@[expose] public section


/-! Finite-opening lower estimate. All endpoint deletions are handled by
Mathlib's actual interval-integral order theorem on the open interval. -/
noncomputable section
open Filter MeasureTheory Set Real
open scoped Topology Interval
namespace HarmonicMeasure.Analytic

theorem inverse_square_rpow_integral {L T : ℝ} (hL : 0<L) (hT : 0<T) :
    (∫ α in L..T,α^(-2 : ℝ))=L⁻¹-T⁻¹ := by
  have h := integral_rpow (a := L) (b := T) (r := (-2 : ℝ))
    (Or.inr ⟨by norm_num,notMem_uIcc_of_lt hL hT⟩)
  norm_num only [show (-2 : ℝ)+1=-1 by norm_num] at h
  simpa only [Real.rpow_neg_one,div_neg,div_one,neg_sub] using h

theorem finite_opening_profile_lower (e : ℝ → ℝ) (f L T : ℝ)
    (hL : 1≤L) (hLT : L≤T) (he : IntegrableOn e (Icc 1 T))
    (hbelow : ∀ α : ℝ,1≤α → α<L → e α=1)
    (habove : ∀ α : ℝ,L≤α → α≤T → f/α-(f/α)^2/2≤e α) :
    L-1-f*Real.log L-f^2/(2*L)≤(∫ α in (1 : ℝ)..T,e α)-f*Real.log T := by
  have hLp : 0<L := lt_of_lt_of_le zero_lt_one hL
  have hTp : 0<T := hLp.trans_le hLT
  have hE1 : IntervalIntegrable e volume 1 L :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hL).mpr (he.mono_set (Icc_subset_Icc le_rfl hLT))
  have hE2 : IntervalIntegrable e volume L T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hLT).mpr (he.mono_set (Icc_subset_Icc hL le_rfl))
  have hBelow : L-1≤∫ α in (1 : ℝ)..L,e α := by
    have hb := intervalIntegral.integral_mono_on_of_le_Ioo hL
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 1 L) hE1
      (fun α hα => by rw [hbelow α hα.1.le hα.2])
    simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_one] using hb
  have hzero : (0 : ℝ)∉[[L,T]] := notMem_uIcc_of_lt hLp hTp
  have hi1 : IntervalIntegrable (fun α : ℝ => α⁻¹) volume L T := by
    simpa only [Real.rpow_neg_one] using
      (intervalIntegral.intervalIntegrable_rpow (μ := (volume : Measure ℝ)) (r := (-1 : ℝ)) (Or.inr hzero))
  have hi2 : IntervalIntegrable (fun α : ℝ => α^(-2 : ℝ)) volume L T :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr hzero)
  let q : ℝ → ℝ := fun α => f*α⁻¹-(f^2/2)*α^(-2 : ℝ)
  have hiq : IntervalIntegrable q volume L T := (hi1.const_mul f).sub (hi2.const_mul (f^2/2))
  have hqLower : (∫ α in L..T,q α)≤∫ α in L..T,e α := by
    apply intervalIntegral.integral_mono_on hLT hiq hE2
    intro α hα
    have hαp : 0<α := hLp.trans_le hα.1
    have heq : q α=f/α-(f/α)^2/2 := by
      dsimp [q]
      rw [Real.rpow_neg hαp.le,Real.rpow_two]
      field_simp
      <;> ring
    rw [heq]
    exact habove α hα.1 hα.2
  have hqIntegral : (∫ α in L..T,q α)=
      f*(Real.log T-Real.log L)-(f^2/2)*(L⁻¹-T⁻¹) := by
    calc
      _ = (∫ α in L..T,f*α⁻¹)-(∫ α in L..T,(f^2/2)*α^(-2 : ℝ)) :=
        intervalIntegral.integral_sub (hi1.const_mul f) (hi2.const_mul (f^2/2))
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
          integral_inv_of_pos hLp hTp,inverse_square_rpow_integral hLp hTp,
          Real.log_div hTp.ne' hLp.ne']
  rw [hqIntegral] at hqLower
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hE1 hE2
  have htail : 0≤(f^2/2)*T⁻¹ := mul_nonneg (by positivity) (inv_nonneg.mpr hTp.le)
  have heq : f^2/(2*L)=(f^2/2)*L⁻¹ := by ring
  rw [heq]
  nlinarith only [hBelow,hqLower,hsplit,htail]

theorem trace_quadratic_remainder_le {f L D : ℝ} (hf : 0≤f) (hL : 0<L) (hfD : f≤D*L) :
    f^2/(2*L)≤(D/2)*f := by
  apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ)<2) hL)).mpr
  have h := mul_le_mul_of_nonneg_right hfD hf
  nlinarith only [h]

end HarmonicMeasure.Analytic
