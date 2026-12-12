module

public import KelvinVectorField

@[expose] public section


/-! Literal divergence identity of the Newtonian Kelvin gradient field.
The derivative cancellation is kernel-checked real algebra, with no
harmonicity premise in this differential identity. -/
noncomputable section
set_option autoImplicit false
open Set Filter InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace
namespace HarmonicMeasure.Potential

theorem classicalDivergence_kelvinGradientField (d : ℕ) {u : Euclidean d→ℝ}
    {V : Euclidean d→Euclidean d} {H : Euclidean d→L[ℝ] Euclidean d}
    {x : Euclidean d} (hx : x≠0)
    (hu : HasGradientAt u (V (unitInversion d x)) (unitInversion d x))
    (hV : HasFDerivAt V H (unitInversion d x)) :
    BMCompactPDE.classicalDivergence (kelvinGradientField d u V) x=
      ‖x‖^(-(d : ℝ)-2)*LinearMap.trace ℝ (Euclidean d) H.toLinearMap := by
  have hi := (hasFDerivAt_unitInversion d hx).differentiableAt
  have ha := BMCompactPDE.hasFDerivAt_norm_rpow_nonzero (-(d : ℝ)) hx
  have hw : DifferentiableAt ℝ (fun y=>V (unitInversion d y)) x := hV.differentiableAt.comp x hi
  have hb := differentiableAt_kelvinRadialCoefficient d hx hu hV
  have hid : DifferentiableAt ℝ (fun y : Euclidean d=>y) x := differentiableAt_id
  have hav : DifferentiableAt ℝ (fun y=>‖y‖^(-(d : ℝ)) • V (unitInversion d y)) x := ha.differentiableAt.smul hw
  have hbx : DifferentiableAt ℝ (fun y=>kelvinRadialCoefficient d u V y • y) x := hb.smul hid
  change BMCompactPDE.classicalDivergence
    (fun y=>‖y‖^(-(d : ℝ)) • V (unitInversion d y)+kelvinRadialCoefficient d u V y • y) x=_
  rw [classicalDivergence_add_of_differentiable d hav hbx,
    classicalDivergence_smul_of_differentiable d ha hw,
    classicalDivergence_comp_unitInversion d hx hV,
    classicalDivergence_smul_of_differentiable d hb.hasFDerivAt hid,
    classicalDivergence_id,fderiv_kelvinRadialCoefficient_self d hx hu hV]
  simp only [smul_apply,smul_eq_mul,coe_innerSL_apply]
  dsimp only [kelvinRadialCoefficient]
  have hr : 0<‖x‖ := norm_pos_iff.mpr hx
  have h2 : ‖x‖^(-(d : ℝ)-2)=‖x‖^(-(d : ℝ))*‖x‖^(-2 : ℝ) := by
    rw [←Real.rpow_add hr]
    rfl
  have h4 : ‖x‖^(-(d : ℝ)-4)=‖x‖^(-(d : ℝ))*‖x‖^(-2 : ℝ)*‖x‖^(-2 : ℝ) := by
    rw [←Real.rpow_add hr,←Real.rpow_add hr]
    congr 1
    ring
  have hi4 : ‖x‖^(-4 : ℝ)=‖x‖^(-2 : ℝ)*‖x‖^(-2 : ℝ) := by
    rw [←Real.rpow_add hr]
    norm_num
  rw [h2,h4,hi4]
  ring

theorem gradient_kelvinTransform_eq_field (d : ℕ) {u : Euclidean d→ℝ}
    {x : Euclidean d} (hx : x≠0) (hu : DifferentiableAt ℝ u (unitInversion d x)) :
    gradient (kelvinTransform d u) x=kelvinGradientField d u (gradient u) x :=
  (hasGradientAt_kelvinTransform d hx hu.hasGradientAt).gradient

end HarmonicMeasure.Potential
