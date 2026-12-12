module

public import HarmonicMeasure.RegularizedLogGradient

@[expose] public section


/-! The exact scalar entropy primitive used in the paper's localized W
identity, its literal Hessian trace, and a uniform bound on0<v≤1. -/
noncomputable section
open Filter MeasureTheory Set InnerProductSpace
open HarmonicMeasure.Reduction
open scoped Topology ContDiff InnerProductSpace
namespace HarmonicMeasure.Contact

def entropyPrimitive (r : ℝ) : ℝ := r*Real.log r-r

theorem entropyPrimitive_hasDerivAt {r : ℝ} (hr : 0<r) :
    HasDerivAt entropyPrimitive (Real.log r) r := by
  have hh := ((hasDerivAt_id r).mul (Real.hasDerivAt_log hr.ne')).sub (hasDerivAt_id r)
  convert! hh using 1 <;>
    simp only [entropyPrimitive,Pi.mul_apply,Pi.sub_apply,id_eq] <;> field_simp [hr.ne'] <;>ring

theorem entropyPrimitive_comp_contDiff (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x,0<v x) :
    ContDiff ℝ ∞ (fun x => entropyPrimitive (v x)) := by
  exact (hv.mul (hv.log (fun x => (hpos x).ne'))).sub hv

theorem entropyPrimitive_gradient (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x,0<v x) (x : Ambient d) :
    gradient (fun y => entropyPrimitive (v y)) x=Real.log (v x) • gradient v x := by
  have hh := (entropyPrimitive_hasDerivAt (hpos x)).comp_hasFDerivAt x
    ((hv.differentiable (by simp) x).hasFDerivAt)
  unfold gradient
  change (toDual ℝ (Ambient d)).symm (fderiv ℝ (entropyPrimitive ∘ v) x)=_
  rw [hh.fderiv,map_smul]

def logValueGradient {d : ℕ} (v : Ambient d → ℝ) (x : Ambient d) : Ambient d :=
  Real.log (v x) • gradient v x

theorem logValueGradient_fderiv (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x,0<v x) (x : Ambient d) :
    fderiv ℝ (logValueGradient v) x=
      Real.log (v x) • rawHessian v x+
        ((v x)⁻¹ • fderiv ℝ v x).smulRight (gradient v x) := by
  have hG := ((smooth_gradient d v hv).differentiable (by simp) x).hasFDerivAt
  have hL := (Real.hasDerivAt_log (hpos x).ne').comp_hasFDerivAt x
    ((hv.differentiable (by simp) x).hasFDerivAt)
  exact (hL.smul hG).fderiv

theorem fderiv_eq_innerSL_gradient (d : ℕ) (v : Ambient d → ℝ) (x : Ambient d) :
    fderiv ℝ v x=innerSL ℝ (gradient v x) := by
  change fderiv ℝ v x=(toDual ℝ (Ambient d)) ((toDual ℝ (Ambient d)).symm (fderiv ℝ v x))
  rw [LinearIsometryEquiv.apply_symm_apply]

theorem entropyPrimitive_hessianTrace (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x,0<v x) (x : Ambient d) :
    hessianTrace (fun y => entropyPrimitive (v y)) x=
      Real.log (v x)*hessianTrace v x+energyWeight v x := by
  have heq : gradient (fun y => entropyPrimitive (v y))=logValueGradient v :=
    funext (entropyPrimitive_gradient d v hv hpos)
  change LinearMap.trace ℝ (Ambient d)
    (fderiv ℝ (gradient (fun y => entropyPrimitive (v y))) x).toLinearMap=_
  rw [heq,logValueGradient_fderiv d v hv hpos x]
  change LinearMap.trace ℝ (Ambient d)
    (Real.log (v x) • (rawHessian v x).toLinearMap+
      (((v x)⁻¹ • fderiv ℝ v x).toLinearMap.smulRight (gradient v x)))=_
  rw [map_add,map_smul,LinearMap.trace_smulRight]
  simp only [ContinuousLinearMap.coe_coe,ContinuousLinearMap.smul_apply,smul_eq_mul]
  rw [fderiv_eq_innerSL_gradient,innerSL_apply_apply,real_inner_self_eq_norm_sq]
  dsimp [hessianTrace,energyWeight,pointWeight]
  ring

theorem entropyPrimitive_abs_le_one {r : ℝ} (hr : 0<r) (hr1 : r≤1) :
    |entropyPrimitive r|≤1 := by
  have hlo := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hr) hr.le
  have heq : r*(1-r⁻¹)=r-1 := by field_simp
  rw [heq] at hlo
  have hhi : r*Real.log r≤0 :=
    mul_nonpos_of_nonneg_of_nonpos hr.le (Real.log_nonpos hr.le hr1)
  apply abs_le.mpr
  constructor <;> dsimp [entropyPrimitive] <;> linarith

end HarmonicMeasure.Contact
