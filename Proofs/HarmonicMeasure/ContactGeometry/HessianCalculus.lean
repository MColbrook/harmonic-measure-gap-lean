module

public import HarmonicMeasure.Maximum.MaximumLipschitz
public import HarmonicMeasure.ContactGeometry.ContactNormal
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section


/-! Actual Riesz Hessian symmetry and differentiation of its gradient norm.
No symmetry or derivative formula is postulated as a structure field. -/
noncomputable section
open MeasureTheory Set Filter
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace

namespace HarmonicMeasure.Contact

theorem rawHessian_symmetric (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (x a b : Ambient d) :
    inner ℝ a ((rawHessian v x) b) = inner ℝ b ((rawHessian v x) a) := by
  have hG := ((smooth_gradient d v hv).differentiable (by simp) x).hasFDerivAt
  have hPost := (InnerProductSpace.toDual ℝ (Ambient d)).toContinuousLinearMap.hasFDerivAt.comp x hG
  have heq : fderiv ℝ v = (fun z => (InnerProductSpace.toDual ℝ (Ambient d)) (gradient v z)) := by
    funext z
    exact toDual_gradient.symm
  have hSecond : fderiv ℝ (fderiv ℝ v) x =
      (InnerProductSpace.toDual ℝ (Ambient d)).toContinuousLinearMap ∘L rawHessian v x := by
    rw [heq]
    convert! hPost.fderiv using 1
  have hs := (hv.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) a b
  change (fderiv ℝ (fderiv ℝ v) x a) b = (fderiv ℝ (fderiv ℝ v) x b) a at hs
  rw [hSecond] at hs
  change inner ℝ (rawHessian v x a) b = inner ℝ (rawHessian v x b) a at hs
  calc
    inner ℝ a (rawHessian v x b) = inner ℝ (rawHessian v x b) a := real_inner_comm _ _
    _ = inner ℝ (rawHessian v x a) b := hs.symm
    _ = inner ℝ b (rawHessian v x a) := real_inner_comm _ _

theorem gradient_norm_differentiableAt (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (x : Ambient d) (hg : gradient v x ≠ 0) :
    DifferentiableAt ℝ (fun z => ‖gradient v z‖) x :=
  ((smooth_gradient d v hv).differentiable (by simp) x).norm ℝ hg

theorem gradient_norm_fderiv_apply (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (x : Ambient d) (hg : gradient v x ≠ 0) (a : Ambient d) :
    fderiv ℝ (fun z => ‖gradient v z‖) x a =
      inner ℝ (unitGradient (gradient v x)) ((rawHessian v x) a) := by
  have hN := (gradient_norm_differentiableAt d v hv x hg).hasFDerivAt
  have hG := ((smooth_gradient d v hv).differentiable (by simp) x).hasFDerivAt
  have hS := (hN.pow 2).unique hG.norm_sq
  have hA := congrArg (fun L : Ambient d →L[ℝ] ℝ => L a) hS
  have hnorm : 0 < ‖gradient v x‖ := norm_pos_iff.mpr hg
  have heq : ‖gradient v x‖ * fderiv ℝ (fun z => ‖gradient v z‖) x a =
      inner ℝ (gradient v x) ((rawHessian v x) a) := by
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      smul_eq_mul, pow_one, Nat.cast_ofNat, innerSL_apply_apply] at hA
    simp only [Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat] at hA
    change 2 * ‖gradient v x‖ * fderiv ℝ (fun z => ‖gradient v z‖) x a =
      2 * inner ℝ (gradient v x) (rawHessian v x a) at hA
    linarith
  rw [unitGradient, inner_smul_left]
  change _ = ‖gradient v x‖⁻¹ * inner ℝ (gradient v x) ((rawHessian v x) a)
  rw [← heq]
  field_simp [hnorm.ne']

end HarmonicMeasure.Contact

