module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section


/-! Entropy Jensen inequality derived from Mathlib's kernel-checked logarithm
tangent inequality. Integrability requirements are stated explicitly here;
compact smooth tests discharge them in the actual heat application. -/
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal
namespace HarmonicMeasure.Analytic

theorem log_relative_tangent {F L A : ℝ} (hF : 0<F) (hL : 0<L) (hA : 0<A) :
    F*Real.log L≤F*Real.log F+F*Real.log A+L/A-F := by
  have h := Real.log_le_sub_one_of_pos (div_pos hL (mul_pos hA hF))
  rw [Real.log_div hL.ne' (mul_pos hA hF).ne',Real.log_mul hA.ne' hF.ne'] at h
  have hm := mul_le_mul_of_nonneg_left h hF.le
  have he : F*(L/(A*F))=L/A := by field_simp
  simp only [mul_sub,mul_add,mul_one] at hm
  rw [he] at hm
  linarith

theorem integral_entropy_variational {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (ψ F L : α → ℝ) (hψ : ∀ x,0≤ψ x) (hF : ∀ x,0<F x) (hL : ∀ x,0<L x)
    (hiF : Integrable (fun x => ψ x*F x) μ)
    (hiL : Integrable (fun x => ψ x*L x) μ)
    (hiFF : Integrable (fun x => ψ x*F x*Real.log (F x)) μ)
    (hiFL : Integrable (fun x => ψ x*F x*Real.log (L x)) μ)
    {A : ℝ} (hA : 0<A) :
    (∫ x,ψ x*F x*Real.log (L x) ∂μ)≤
      (∫ x,ψ x*F x*Real.log (F x) ∂μ)+
      Real.log A*(∫ x,ψ x*F x ∂μ)+A⁻¹*(∫ x,ψ x*L x ∂μ)-(∫ x,ψ x*F x ∂μ) := by
  have hm : Integrable (fun x => ψ x*F x*Real.log (F x)+
      Real.log A*(ψ x*F x)+A⁻¹*(ψ x*L x)-ψ x*F x) μ :=
    ((hiFF.add (hiF.const_mul (Real.log A))).add (hiL.const_mul A⁻¹)).sub hiF
  have hp (x : α) : ψ x*F x*Real.log (L x)≤ψ x*F x*Real.log (F x)+
      Real.log A*(ψ x*F x)+A⁻¹*(ψ x*L x)-ψ x*F x := by
    have h := mul_le_mul_of_nonneg_left (log_relative_tangent (hF x) (hL x) hA) (hψ x)
    convert! h using 1 <;> ring
  have hb := integral_mono hiFL hm hp
  have hs := integral_sub ((hiFF.add (hiF.const_mul (Real.log A))).add (hiL.const_mul A⁻¹)) hiF
  have ha := integral_add (hiFF.add (hiF.const_mul (Real.log A))) (hiL.const_mul A⁻¹)
  have ha' := integral_add hiFF (hiF.const_mul (Real.log A))
  simp only [Pi.add_apply,Pi.sub_apply] at hs ha ha'
  rw [hs,ha,ha',integral_const_mul,integral_const_mul] at hb
  exact hb

theorem integral_entropy_jensen {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (ψ F L : α → ℝ) (hψ : ∀ x,0≤ψ x) (hF : ∀ x,0<F x) (hL : ∀ x,0<L x)
    (hiF : Integrable (fun x => ψ x*F x) μ)
    (hiL : Integrable (fun x => ψ x*L x) μ)
    (hiFF : Integrable (fun x => ψ x*F x*Real.log (F x)) μ)
    (hiFL : Integrable (fun x => ψ x*F x*Real.log (L x)) μ)
    (hM : 0<∫ x,ψ x*F x ∂μ) (hY : 0<∫ x,ψ x*L x ∂μ) :
    (∫ x,ψ x*F x*Real.log (L x) ∂μ)≤
      (∫ x,ψ x*F x*Real.log (F x) ∂μ)+
      (∫ x,ψ x*F x ∂μ)*Real.log ((∫ x,ψ x*L x ∂μ)/(∫ x,ψ x*F x ∂μ)) := by
  have h := integral_entropy_variational μ ψ F L hψ hF hL hiF hiL hiFF hiFL (div_pos hY hM)
  have he : ((∫ x,ψ x*L x ∂μ)/(∫ x,ψ x*F x ∂μ))⁻¹*(∫ x,ψ x*L x ∂μ)=
      ∫ x,ψ x*F x ∂μ := by field_simp
  rw [he] at h
  linarith

end HarmonicMeasure.Analytic
