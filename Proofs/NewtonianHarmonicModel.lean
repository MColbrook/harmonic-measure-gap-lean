module

public import NewtonianClassical
public import HarmonicMeasure.ContactGeometry.ContactNormal
public import Mathlib.Tactic

@[expose] public section


/-!
The Newtonian local model of Section 6. Away from the pole, the gradient and Hessian of the norm power determine its harmonicity, normal ratio and tangential eigenvalues. The derivative formulas use Murat Akman's MIT-licensed proofs at revision `e2a5ea98194ce82d5828af6a5d0651c001d30e9b`.
-/
noncomputable section
open Filter Set Metric InnerProductSpace
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace
namespace HarmonicMeasure.LocalModels
open Potential
variable (d : ℕ) [NeZero d]

def newtonianModel (x : Euclidean d) : ℝ := ‖x‖^(2-(d : ℝ))

theorem newtonianModel_contDiffAt {x : Euclidean d} (hx : x≠0) :
    ContDiffAt ℝ ∞ (newtonianModel d) x :=
  (contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)

theorem newtonianModel_gradient {x : Euclidean d} (hx : x≠0) :
    gradient (newtonianModel d) x=((2-(d : ℝ))*‖x‖^(-(d : ℝ))) • x := by
  have h := (BMCompactPDE.hasGradientAt_scalar_norm_rpow
    (E:=Euclidean d) 1 (2-(d : ℝ)) hx).gradient
  have hFun : (BMCompactPDE.radialPowerProfile 1 (2-(d : ℝ)) : Euclidean d→ℝ)=newtonianModel d := by
    funext y
    simp only [BMCompactPDE.radialPowerProfile,newtonianModel,one_mul]
  rw [hFun] at h
  simpa only [one_mul,show (2-(d : ℝ))-2=-(d : ℝ) by ring] using h

theorem newtonianModel_hessian_apply {x : Euclidean d} (hx : x≠0) (u : Euclidean d) :
    rawHessian (newtonianModel d) x u=
      ((2-(d : ℝ))*‖x‖^(-(d : ℝ))) • u+
      (((2-(d : ℝ))*(-(d : ℝ))*‖x‖^(-(d : ℝ)-2))*inner ℝ x u) • x := by
  let a : ℝ := 2-(d : ℝ)
  let V : Euclidean d→Euclidean d := fun y => ‖y‖^(-(d : ℝ)) • y
  have heq : gradient (newtonianModel d)=ᶠ[𝓝 x] fun y => a • V y := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    rw [newtonianModel_gradient d hy]
    simp only [a,V,smul_smul]
  have hFD : HasFDerivAt (fun y : Euclidean d => a • V y)
      (a • (‖x‖^(-(d : ℝ)) • ContinuousLinearMap.id ℝ (Euclidean d)+
        (((-(d : ℝ))*‖x‖^(-(d : ℝ)-2)) • innerSL ℝ x).smulRight x)) x :=
    (BMCompactPDE.hasFDerivAt_norm_rpow_smul (-(d : ℝ)) hx).const_smul a
  unfold rawHessian
  rw [heq.fderiv_eq,hFD.fderiv]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_smul',Pi.smul_apply,smul_eq_mul,coe_innerSL_apply,a]
  module

theorem normalSecond_of_eigenvector (H : Euclidean d→L[ℝ]Euclidean d)
    (g : Euclidean d) (lam : ℝ) (hg : g≠0) (hEigen : H g=lam • g) :
    normalSecond H g=lam := by
  have hUnit : H (unitGradient g)=lam • unitGradient g := by
    unfold unitGradient
    rw [map_smul,hEigen,smul_smul,smul_smul]
    congr 1
    ring
  unfold normalSecond
  rw [hUnit,real_inner_smul_right,real_inner_self_eq_norm_sq,
    HarmonicMeasure.Contact.unitGradient_norm_eq_one d g hg]
  ring

theorem newtonianModel_trace {x : Euclidean d} (hx : x≠0) :
    hessianTrace (newtonianModel d) x=0 := by
  let a : ℝ := 2-(d : ℝ)
  let V : Euclidean d→Euclidean d := fun y => ‖y‖^(-(d : ℝ)) • y
  have heq : gradient (newtonianModel d)=ᶠ[𝓝 x] fun y => a • V y := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    rw [newtonianModel_gradient d hy]
    simp only [a,V,smul_smul]
  unfold hessianTrace rawHessian
  rw [heq.fderiv_eq]
  change BMCompactPDE.classicalDivergence (fun y => a • V y) x=0
  rw [BMCompactPDE.classicalDivergence_const_smul a
    (BMCompactPDE.hasFDerivAt_norm_rpow_smul (-(d : ℝ)) hx).differentiableAt]
  rw [BMCompactPDE.classicalDivergence_norm_rpow_smul (-(d : ℝ)) hx]
  simp [Euclidean]

theorem newtonianModel_radial_eigenvector {x : Euclidean d} (hx : x≠0) :
    rawHessian (newtonianModel d) x x=
      ((1-(d : ℝ))*(2-(d : ℝ))*‖x‖^(-(d : ℝ))) • x := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hPow : ‖x‖^(-(d : ℝ)-2)*‖x‖^2=‖x‖^(-(d : ℝ)) := by
    rw [←Real.rpow_two,←Real.rpow_add hr]
    congr 1
    ring
  rw [newtonianModel_hessian_apply d hx,real_inner_self_eq_norm_sq]
  rw [←add_smul]
  congr 1
  calc
    (2-(d : ℝ))*‖x‖^(-(d : ℝ))+
        ((2-(d : ℝ))*(-(d : ℝ))*‖x‖^(-(d : ℝ)-2))*‖x‖^2=
      (2-(d : ℝ))*‖x‖^(-(d : ℝ))+
        (2-(d : ℝ))*(-(d : ℝ))*(‖x‖^(-(d : ℝ)-2)*‖x‖^2) := by ring
    _ = _ := by rw [hPow];ring

theorem newtonianModel_gradient_ne_zero (hd : 3 ≤ d) {x : Euclidean d} (hx : x≠0) :
    gradient (newtonianModel d) x≠0 := by
  have hdR : (3 : ℝ)≤d := by exact_mod_cast hd
  rw [newtonianModel_gradient d hx]
  exact smul_ne_zero (mul_ne_zero (by linarith)
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _).ne') hx

theorem newtonianModel_normalSecond (hd : 3 ≤ d) {x : Euclidean d} (hx : x≠0) :
    normalSecond (rawHessian (newtonianModel d) x) (gradient (newtonianModel d) x)=
      (1-(d : ℝ))*(2-(d : ℝ))*‖x‖^(-(d : ℝ)) := by
  apply normalSecond_of_eigenvector d _ _ _ (newtonianModel_gradient_ne_zero d hd hx)
  rw [newtonianModel_gradient d hx,map_smul,newtonianModel_radial_eigenvector d hx,
    smul_smul,smul_smul]
  congr 1
  ring

theorem newtonianModel_energyWeight {x : Euclidean d} (hx : x≠0) :
    energyWeight (newtonianModel d) x=(2-(d : ℝ))^2*‖x‖^(-(d : ℝ)) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hP : ‖x‖^(-(d : ℝ))≠0 := (Real.rpow_pos_of_pos hr _).ne'
  have hPow : ‖x‖^(2-(d : ℝ))=‖x‖^(-(d : ℝ))*‖x‖^2 := by
    rw [←Real.rpow_two,←Real.rpow_add hr]
    congr 1
    ring
  simp only [energyWeight,pointWeight,newtonianModel_gradient d hx,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs,newtonianModel]
  rw [hPow]
  field_simp [hP,hr.ne']
  <;> ring

theorem newtonianModel_normal_ratio (hd : 3 ≤ d) {x : Euclidean d} (hx : x≠0) :
    normalSecond (rawHessian (newtonianModel d) x) (gradient (newtonianModel d) x)/
      energyWeight (newtonianModel d) x=((d : ℝ)-1)/((d : ℝ)-2) := by
  have hdR : (3 : ℝ)≤d := by exact_mod_cast hd
  have hA : 2-(d : ℝ)≠0 := by linarith
  have hB : (d : ℝ)-2≠0 := by linarith
  have hP : ‖x‖^(-(d : ℝ))≠0 := (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _).ne'
  rw [newtonianModel_normalSecond d hd hx,newtonianModel_energyWeight d hx]
  field_simp [hA,hB,hP]
  <;> ring

theorem newtonianModel_tangentHessian (hd : 3 ≤ d) {x : Euclidean d} (hx : x≠0)
    (u : Euclidean d) (hu : inner ℝ (gradient (newtonianModel d) x) u=0) :
    rawHessian (newtonianModel d) x u=((2-(d : ℝ))*‖x‖^(-(d : ℝ))) • u := by
  have hdR : (3 : ℝ)≤d := by exact_mod_cast hd
  have hA : (2-(d : ℝ))*‖x‖^(-(d : ℝ))≠0 :=
    mul_ne_zero (by linarith) (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _).ne'
  rw [newtonianModel_gradient d hx,real_inner_smul_left] at hu
  have hxu : inner ℝ x u=0 := (mul_eq_zero.mp hu).resolve_left hA
  rw [newtonianModel_hessian_apply d hx,hxu,mul_zero,zero_smul,add_zero]

theorem newtonianModel_normal_ratio_m (m : ℕ) (hm : 2 ≤ m)
    {x : Euclidean (m+1)} (hx : x≠0) :
    normalSecond (rawHessian (newtonianModel (m+1)) x) (gradient (newtonianModel (m+1)) x)/
      energyWeight (newtonianModel (m+1)) x=(m : ℝ)/((m : ℝ)-1) := by
  have h := newtonianModel_normal_ratio (m+1) (by omega : 3 ≤ m+1) hx
  convert h using 1 <;> push_cast <;> congr 1 <;> ring

theorem newtonian_positive_harmonic_model (hd : 3 ≤ d) {x : Euclidean d} (hx : x≠0) :
    ContDiffAt ℝ ∞ (newtonianModel d) x ∧ 0 < newtonianModel d x ∧
      gradient (newtonianModel d) x≠0 ∧ 0 < energyWeight (newtonianModel d) x ∧
      hessianTrace (newtonianModel d) x=0 ∧
      normalSecond (rawHessian (newtonianModel d) x) (gradient (newtonianModel d) x)/
        energyWeight (newtonianModel d) x=((d : ℝ)-1)/((d : ℝ)-2) ∧
      ∀ u : Euclidean d,inner ℝ (gradient (newtonianModel d) x) u=0 →
        rawHessian (newtonianModel d) x u=((2-(d : ℝ))*‖x‖^(-(d : ℝ))) • u := by
  have hPos : 0 < newtonianModel d x := Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _
  refine ⟨newtonianModel_contDiffAt d hx,hPos,newtonianModel_gradient_ne_zero d hd hx,?_,
    newtonianModel_trace d hx,newtonianModel_normal_ratio d hd hx,?_⟩
  · exact pointWeight_pos _ _ hPos (norm_pos_iff.mpr (newtonianModel_gradient_ne_zero d hd hx))
  · exact fun u hu => newtonianModel_tangentHessian d hd hx u hu

end HarmonicMeasure.LocalModels
