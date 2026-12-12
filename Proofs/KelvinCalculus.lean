module

public import KelvinBasics
public import Mathlib.LinearAlgebra.Trace

@[expose] public section


/-! Differential identities for the actual Kelvin transform. The divergence
is the trace of the genuine Fréchet derivative, as in the attributed Akman
calculus foundation. No harmonicity or desired transform equation is assumed.
-/

noncomputable section
open Set Filter InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

namespace HarmonicMeasure.Potential

theorem classicalDivergence_smul_of_hasFDerivAt (d : ℕ)
    {a : Euclidean d → ℝ} {a' : Euclidean d →L[ℝ] ℝ}
    {V : Euclidean d → Euclidean d} {V' : Euclidean d →L[ℝ] Euclidean d}
    {x : Euclidean d} (ha : HasFDerivAt a a' x) (hV : HasFDerivAt V V' x) :
    BMCompactPDE.classicalDivergence (fun y => a y • V y) x =
      a x * LinearMap.trace ℝ (Euclidean d) V'.toLinearMap + a' (V x) := by
  change LinearMap.trace ℝ (Euclidean d) (fderiv ℝ (a • V) x).toLinearMap = _
  rw [(ha.smul hV).fderiv]
  change LinearMap.trace ℝ (Euclidean d)
    (a x • V'.toLinearMap + a'.toLinearMap.smulRight (V x)) = _
  rw [map_add, map_smul, LinearMap.trace_smulRight]
  rfl

theorem classicalDivergence_comp_unitInversion (d : ℕ)
    {V : Euclidean d → Euclidean d} {V' : Euclidean d →L[ℝ] Euclidean d}
    {x : Euclidean d} (hx : x ≠ 0) (hV : HasFDerivAt V V' (unitInversion d x)) :
    BMCompactPDE.classicalDivergence (fun y => V (unitInversion d y)) x =
      ‖x‖ ^ (-2 : ℝ) * LinearMap.trace ℝ (Euclidean d) V'.toLinearMap +
        (-2 : ℝ) * ‖x‖ ^ (-4 : ℝ) * inner ℝ x (V' x) := by
  have hh := hV.comp x (hasFDerivAt_unitInversion d hx)
  change LinearMap.trace ℝ (Euclidean d) (fderiv ℝ (V ∘ unitInversion d) x).toLinearMap = _
  rw [hh.fderiv]
  have he : V'.comp (‖x‖ ^ (-2 : ℝ) • ContinuousLinearMap.id ℝ (Euclidean d) +
      (((-2 : ℝ) * ‖x‖ ^ (-4 : ℝ)) • innerSL ℝ x).smulRight x) =
      ‖x‖ ^ (-2 : ℝ) • V' +
        (((-2 : ℝ) * ‖x‖ ^ (-4 : ℝ)) • innerSL ℝ x).smulRight (V' x) := by
    ext z
    simp only [ContinuousLinearMap.comp_apply, add_apply,
      smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, map_add, map_smul]
  rw [he]
  change LinearMap.trace ℝ (Euclidean d)
    (‖x‖ ^ (-2 : ℝ) • V'.toLinearMap +
      (((-2 : ℝ) * ‖x‖ ^ (-4 : ℝ)) • innerSL ℝ x).toLinearMap.smulRight (V' x)) = _
  rw [map_add, map_smul, LinearMap.trace_smulRight]
  simp only [ContinuousLinearMap.coe_coe, smul_apply,
    coe_innerSL_apply, smul_eq_mul]

theorem hasGradientAt_kelvinTransform (d : ℕ) {u : Euclidean d → ℝ}
    {x : Euclidean d} (hx : x ≠ 0) {v : Euclidean d}
    (hu : HasGradientAt u v (unitInversion d x)) :
    HasGradientAt (kelvinTransform d u)
      (‖x‖ ^ (-(d : ℝ)) • v +
        (((2-(d : ℝ)) * ‖x‖ ^ (-(d : ℝ)) * u (unitInversion d x) -
          2 * ‖x‖ ^ (-(d : ℝ)-2) * inner ℝ x v) • x)) x := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h2 : ‖x‖ ^ (2-(d : ℝ)) * ‖x‖ ^ (-2 : ℝ) = ‖x‖ ^ (-(d : ℝ)) := by
    rw [←Real.rpow_add hr]
    congr 1
    ring
  have h4 : ‖x‖ ^ (2-(d : ℝ)) * ‖x‖ ^ (-4 : ℝ) = ‖x‖ ^ (-(d : ℝ)-2) := by
    rw [←Real.rpow_add hr]
    congr 1
    ring
  have hh := (hasGradientAt_kelvinWeight d hx).hasFDerivAt.mul
    (hu.hasFDerivAt.comp x (hasFDerivAt_unitInversion d hx))
  apply hasGradientAt_iff_hasFDerivAt.mpr
  convert hh using 1
  · rfl
  · ext z
    simp only [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply,
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, smul_eq_mul, kelvinWeight]
    simp only [Function.comp_def]
    rw [real_inner_comm v x]
    rw [←h2, ←h4]
    ring


end HarmonicMeasure.Potential
