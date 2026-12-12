module

public import KelvinCalculus

@[expose] public section


/-! Euler and divergence identities for the actual unit inversion and
norm-power weight. Existing Mathlib inversion calculus and the attributed
Akman norm-power derivative are reused; every displayed derivative is the
actual Frechet derivative. -/
noncomputable section
set_option autoImplicit false
open Set Filter InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace
namespace HarmonicMeasure.Potential

theorem fderiv_unitInversion_self (d : ℕ) {x : Euclidean d} (hx : x≠0) :
    fderiv ℝ (unitInversion d) x x=(-‖x‖^(-2 : ℝ)) • x := by
  have hr : 0<‖x‖ := norm_pos_iff.mpr hx
  have h4 : ‖x‖^(-4 : ℝ)*‖x‖^2=‖x‖^(-2 : ℝ) := by
    rw [←Real.rpow_two,←Real.rpow_add hr]
    norm_num
  rw [fderiv_unitInversion_apply d hx x,real_inner_self_eq_norm_sq]
  have he : (-2 : ℝ)*‖x‖^(-4 : ℝ)*‖x‖^2=(-2 : ℝ)*‖x‖^(-2 : ℝ) := by
    rw [mul_assoc,h4]
  rw [he]
  module

theorem fderiv_norm_rpow_self (d : ℕ) (q : ℝ) {x : Euclidean d} (hx : x≠0) :
    fderiv ℝ (fun y : Euclidean d=>‖y‖^q) x x=q*‖x‖^q := by
  have hr : 0<‖x‖ := norm_pos_iff.mpr hx
  rw [(BMCompactPDE.hasFDerivAt_norm_rpow_nonzero q hx).fderiv]
  simp only [smul_apply,smul_eq_mul,coe_innerSL_apply,real_inner_self_eq_norm_sq]
  rw [mul_assoc,←Real.rpow_two,←Real.rpow_add hr,show q-2+(2 : ℝ)=q by ring]

theorem classicalDivergence_add_of_differentiable (d : ℕ)
    {V W : Euclidean d→Euclidean d} {x : Euclidean d}
    (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x) :
    BMCompactPDE.classicalDivergence (fun y=>V y+W y) x=
      BMCompactPDE.classicalDivergence V x+BMCompactPDE.classicalDivergence W x := by
  change LinearMap.trace ℝ (Euclidean d) (fderiv ℝ (V+W) x).toLinearMap=_
  rw [fderiv_add hV hW]
  change LinearMap.trace ℝ (Euclidean d)
    ((fderiv ℝ V x).toLinearMap+(fderiv ℝ W x).toLinearMap)=_
  rw [map_add]
  rfl

theorem classicalDivergence_smul_of_differentiable (d : ℕ)
    {a : Euclidean d→ℝ} {a' : Euclidean d→L[ℝ] ℝ}
    {V : Euclidean d→Euclidean d} {x : Euclidean d}
    (ha : HasFDerivAt a a' x) (hV : DifferentiableAt ℝ V x) :
    BMCompactPDE.classicalDivergence (fun y=>a y • V y) x=
      a x*BMCompactPDE.classicalDivergence V x+a' (V x) :=
  classicalDivergence_smul_of_hasFDerivAt d ha hV.hasFDerivAt

theorem fderiv_inner_id_apply (d : ℕ) {V : Euclidean d→Euclidean d}
    {H : Euclidean d→L[ℝ] Euclidean d} {x : Euclidean d}
    (hV : HasFDerivAt V H x) (v : Euclidean d) :
    fderiv ℝ (fun y=>inner ℝ y (V y)) x v=inner ℝ v (V x)+inner ℝ x (H v) := by
  change (fderiv ℝ (fun y=>inner ℝ (id y) (V y)) x) v=_
  rw [((hasFDerivAt_id x).inner ℝ hV).fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply,fderivInnerCLM_apply,id_eq]
  exact add_comm _ _

theorem classicalDivergence_id (d : ℕ) :
    BMCompactPDE.classicalDivergence (fun x : Euclidean d=>x)=(fun _=>(d : ℝ)) := by
  funext x
  simp [BMCompactPDE.classicalDivergence]


end HarmonicMeasure.Potential
