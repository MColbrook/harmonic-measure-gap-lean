module

public import KelvinEuler

@[expose] public section


/-! Differential identities for the actual Kelvin gradient field. No
harmonicity or removable-singularity conclusion is assumed. The scalar
Euler identities are derived from actual Frechet derivative rules. -/
noncomputable section
set_option autoImplicit false
open Set Filter InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace
namespace HarmonicMeasure.Potential

def kelvinRadialCoefficient (d : ℕ) (u : Euclidean d→ℝ) (V : Euclidean d→Euclidean d)
    (x : Euclidean d) : ℝ :=
  (2-(d : ℝ))*‖x‖^(-(d : ℝ))*u (unitInversion d x)-
    2*‖x‖^(-(d : ℝ)-2)*inner ℝ x (V (unitInversion d x))

def kelvinGradientField (d : ℕ) (u : Euclidean d→ℝ) (V : Euclidean d→Euclidean d)
    (x : Euclidean d) : Euclidean d :=
  ‖x‖^(-(d : ℝ)) • V (unitInversion d x)+kelvinRadialCoefficient d u V x • x

theorem fderiv_comp_unitInversion_self (d : ℕ) {u : Euclidean d→ℝ}
    {x v : Euclidean d} (hx : x≠0) (hu : HasGradientAt u v (unitInversion d x)) :
    fderiv ℝ (fun y=>u (unitInversion d y)) x x=
      (-‖x‖^(-2 : ℝ))*inner ℝ x v := by
  have hi := (hasFDerivAt_unitInversion d hx).differentiableAt.hasFDerivAt
  change (fderiv ℝ (u ∘ unitInversion d) x) x=_
  rw [(hu.hasFDerivAt.comp x hi).fderiv,ContinuousLinearMap.comp_apply,
    fderiv_unitInversion_self d hx]
  simp only [InnerProductSpace.toDual_apply_apply,real_inner_smul_right]
  rw [real_inner_comm v x]

theorem fderiv_inner_comp_unitInversion_self (d : ℕ) {V : Euclidean d→Euclidean d}
    {H : Euclidean d→L[ℝ] Euclidean d} {x : Euclidean d} (hx : x≠0)
    (hV : HasFDerivAt V H (unitInversion d x)) :
    fderiv ℝ (fun y=>inner ℝ y (V (unitInversion d y))) x x=
      inner ℝ x (V (unitInversion d x))-‖x‖^(-2 : ℝ)*inner ℝ x (H x) := by
  have hi := (hasFDerivAt_unitInversion d hx).differentiableAt.hasFDerivAt
  have hv := hV.comp x hi
  change (fderiv ℝ (fun y=>inner ℝ y ((V ∘ unitInversion d) y)) x) x=_
  rw [fderiv_inner_id_apply d hv x,ContinuousLinearMap.comp_apply,fderiv_unitInversion_self d hx,
    map_smul,real_inner_smul_right]
  dsimp only [Function.comp_def]
  ring

theorem differentiableAt_kelvinRadialCoefficient (d : ℕ) {u : Euclidean d→ℝ}
    {V : Euclidean d→Euclidean d} {H : Euclidean d→L[ℝ] Euclidean d}
    {x : Euclidean d} (hx : x≠0)
    (hu : HasGradientAt u (V (unitInversion d x)) (unitInversion d x))
    (hV : HasFDerivAt V H (unitInversion d x)) :
    DifferentiableAt ℝ (kelvinRadialCoefficient d u V) x := by
  have hi := (hasFDerivAt_unitInversion d hx).differentiableAt
  have ha := (BMCompactPDE.hasFDerivAt_norm_rpow_nonzero (-(d : ℝ)) hx).differentiableAt
  have hc := (BMCompactPDE.hasFDerivAt_norm_rpow_nonzero (-(d : ℝ)-2) hx).differentiableAt
  exact ((ha.const_mul (2-(d : ℝ))).mul (hu.differentiableAt.comp x hi)).sub
    ((hc.const_mul 2).mul (differentiableAt_id.inner ℝ (hV.differentiableAt.comp x hi)))

theorem fderiv_kelvinRadialCoefficient_self (d : ℕ) {u : Euclidean d→ℝ}
    {V : Euclidean d→Euclidean d} {H : Euclidean d→L[ℝ] Euclidean d}
    {x : Euclidean d} (hx : x≠0)
    (hu : HasGradientAt u (V (unitInversion d x)) (unitInversion d x))
    (hV : HasFDerivAt V H (unitInversion d x)) :
    fderiv ℝ (kelvinRadialCoefficient d u V) x x=
      -(d : ℝ)*(2-(d : ℝ))*‖x‖^(-(d : ℝ))*u (unitInversion d x)+
      3*(d : ℝ)*‖x‖^(-(d : ℝ)-2)*inner ℝ x (V (unitInversion d x))+
      2*‖x‖^(-(d : ℝ)-4)*inner ℝ x (H x) := by
  let a := fun y : Euclidean d=>‖y‖^(-(d : ℝ))
  let c := fun y : Euclidean d=>‖y‖^(-(d : ℝ)-2)
  let U := fun y=>u (unitInversion d y)
  let P := fun y=>inner ℝ y (V (unitInversion d y))
  have hi := (hasFDerivAt_unitInversion d hx).differentiableAt
  have ha := (BMCompactPDE.hasFDerivAt_norm_rpow_nonzero (-(d : ℝ)) hx).differentiableAt
  have hc := (BMCompactPDE.hasFDerivAt_norm_rpow_nonzero (-(d : ℝ)-2) hx).differentiableAt
  have hU := hu.differentiableAt.comp x hi
  have hP := differentiableAt_id.inner ℝ (hV.differentiableAt.comp x hi)
  have hB := ((ha.hasFDerivAt.const_mul (2-(d : ℝ))).mul hU.hasFDerivAt).sub
    ((hc.hasFDerivAt.const_mul 2).mul hP.hasFDerivAt)
  have haE : fderiv ℝ a x x=(-(d : ℝ))*‖x‖^(-(d : ℝ)) := fderiv_norm_rpow_self d _ hx
  have hcE : fderiv ℝ c x x=(-(d : ℝ)-2)*‖x‖^(-(d : ℝ)-2) := fderiv_norm_rpow_self d _ hx
  have hUE : fderiv ℝ U x x=(-‖x‖^(-2 : ℝ))*inner ℝ x (V (unitInversion d x)) :=
    fderiv_comp_unitInversion_self d hx hu
  have hPE : fderiv ℝ P x x=inner ℝ x (V (unitInversion d x))-‖x‖^(-2 : ℝ)*inner ℝ x (H x) :=
    fderiv_inner_comp_unitInversion_self d hx hV
  change HasFDerivAt (fun y=>(2-(d : ℝ))*a y*U y-2*c y*P y)
    (((2-(d : ℝ))*a x) • fderiv ℝ U x+U x • (2-(d : ℝ)) • fderiv ℝ a x-
      ((2*c x) • fderiv ℝ P x+P x • (2 : ℝ) • fderiv ℝ c x)) x at hB
  change fderiv ℝ (fun y=>(2-(d : ℝ))*a y*U y-2*c y*P y) x x=_
  rw [hB.fderiv]
  simp only [sub_apply,add_apply,smul_apply,smul_eq_mul]
  rw [haE,hcE,hUE,hPE]
  dsimp only [a,c,U,P]
  have hr : 0<‖x‖ := norm_pos_iff.mpr hx
  have h2 : ‖x‖^(-(d : ℝ)-2)=‖x‖^(-(d : ℝ))*‖x‖^(-2 : ℝ) := by
    rw [←Real.rpow_add hr]
    rfl
  have h4 : ‖x‖^(-(d : ℝ)-4)=‖x‖^(-(d : ℝ))*‖x‖^(-2 : ℝ)*‖x‖^(-2 : ℝ) := by
    rw [←Real.rpow_add hr,←Real.rpow_add hr]
    congr 1
    ring
  rw [h2,h4]
  ring

end HarmonicMeasure.Potential
