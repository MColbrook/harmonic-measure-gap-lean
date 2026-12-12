module

public import CriticalLossDomain
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section


/-! Literal positive affine rescaling of the paper's annular function.
The gradient, actual Hessian operator, energy weight, and Lebesgue integral
are transported by proved chain rules and Haar change of variables. -/
noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace Pointwise
namespace HarmonicMeasure.Contact

def annularRescale (d : ℕ) (u : Ambient d → ℝ) (c : Ambient d) (R α : ℝ) :
    Ambient d → ℝ := fun x => α*u (R⁻¹ • (x-c))

theorem annularRescale_gradient (d : ℕ) (u : Ambient d → ℝ)
    (hu : ContDiff ℝ 2 u) (c x : Ambient d) (R α : ℝ) :
    gradient (annularRescale d u c R α) x=
      (α/R) • gradient u (R⁻¹ • (x-c)) := by
  have hφ : HasFDerivAt (fun y : Ambient d => R⁻¹ • (y-c))
      (R⁻¹ • ContinuousLinearMap.id ℝ (Ambient d)) x :=
    ((hasFDerivAt_id x).sub_const c).const_smul R⁻¹
  have hD := ((hu.differentiable (by norm_num) _).hasFDerivAt.comp x hφ).const_mul α
  dsimp only [Function.comp_def,Pi.smul_apply] at hD
  have he : α • (fderiv ℝ u (R⁻¹ • (x-c))).comp
      (R⁻¹ • ContinuousLinearMap.id ℝ (Ambient d))=
      (α/R) • fderiv ℝ u (R⁻¹ • (x-c)) := by
    ext y
    simp [div_eq_mul_inv,mul_assoc]
  change (InnerProductSpace.toDual ℝ (Ambient d)).symm
    (fderiv ℝ (fun y => α*u (R⁻¹ • (y-c))) x)=_
  rw [hD.fderiv,he,map_smul]
  rfl

theorem annularRescale_rawHessian (d : ℕ) (u : Ambient d → ℝ)
    (hu : ContDiff ℝ 2 u) (c x : Ambient d) (R α : ℝ) :
    rawHessian (annularRescale d u c R α) x=
      (α/R^2) • rawHessian u (R⁻¹ • (x-c)) := by
  have hG : ContDiff ℝ 1 (gradient u) := by
    change ContDiff ℝ 1 (fun y => (InnerProductSpace.toDual ℝ (Ambient d)).symm (fderiv ℝ u y))
    exact (InnerProductSpace.toDual ℝ (Ambient d)).symm.contDiff.comp (hu.fderiv_right (by norm_num))
  have heq : gradient (annularRescale d u c R α)=
      fun y => (α/R) • gradient u (R⁻¹ • (y-c)) :=
    funext fun y => annularRescale_gradient d u hu c y R α
  have hφ : HasFDerivAt (fun y : Ambient d => R⁻¹ • (y-c))
      (R⁻¹ • ContinuousLinearMap.id ℝ (Ambient d)) x :=
    ((hasFDerivAt_id x).sub_const c).const_smul R⁻¹
  have hD := ((hG.differentiable (by norm_num) _).hasFDerivAt.comp x hφ).const_smul (α/R)
  dsimp only [Function.comp_def,Pi.smul_apply] at hD
  change HasFDerivAt (fun y : Ambient d => (α/R) • gradient u (R⁻¹ • (y-c))) _ x at hD
  unfold rawHessian
  rw [heq,hD.fderiv]
  ext y
  simp [div_eq_mul_inv,pow_two,smul_smul,mul_assoc]

theorem annularRescale_energyWeight (d : ℕ) (u : Ambient d → ℝ)
    (hu : ContDiff ℝ 2 u) (c x : Ambient d) (R α : ℝ)
    (hR : 0<R) (hα : 0<α) :
    energyWeight (annularRescale d u c R α) x=
      (α/R^2)*energyWeight u (R⁻¹ • (x-c)) := by
  rw [energyWeight,pointWeight,annularRescale_gradient d u hu]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hα hR)]
  unfold annularRescale energyWeight pointWeight
  field_simp

theorem annularRescale_hessian_energy (d : ℕ) (u : Ambient d → ℝ)
    (hu : ContDiff ℝ 2 u) (c x : Ambient d) (R α : ℝ)
    (hR : 0<R) (hα : 0<α) :
    ‖rawHessian (annularRescale d u c R α) x‖+
      energyWeight (annularRescale d u c R α) x=
      (α/R^2)*(‖rawHessian u (R⁻¹ • (x-c))‖+energyWeight u (R⁻¹ • (x-c))) := by
  rw [annularRescale_rawHessian d u hu,annularRescale_energyWeight d u hu c x R α hR hα,
    norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hα (sq_pos_of_pos hR))]
  ring

theorem annularRescale_reference_gradient (d : ℕ) (u : Ambient d → ℝ)
    (hu : ContDiff ℝ 2 u) (c y : Ambient d) (R α β : ℝ)
    (hR : 0<R) (hα : 0<α) :
    ‖gradient (annularRescale d u c R α) (c+R • y)‖<(α/R)*β ↔
      ‖gradient u y‖<β := by
  rw [annularRescale_gradient d u hu]
  have he : R⁻¹ • (c+R • y-c)=y := by
    rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hR.ne',one_smul]
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hα hR)]
  exact mul_lt_mul_iff_right₀ (div_pos hα hR)

end HarmonicMeasure.Contact
