module

public import HarmonicMeasure.ContactGeometry.HessianCalculus
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section


/-! The derivative of the actual normalized gradient and actual contact map.
The normal derivative is constructed from the genuine Hessian and projection.
-/
noncomputable section
open MeasureTheory Set Filter
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace

namespace HarmonicMeasure.Contact

def normalMap (d : ℕ) (v : Ambient d → ℝ) (x : Ambient d) : Ambient d :=
  unitGradient (gradient v x)

def tangentProjection (d : ℕ) (n : Ambient d) : Ambient d →L[ℝ] Ambient d :=
  ContinuousLinearMap.id ℝ (Ambient d) - (innerSL ℝ n).smulRight n

def normalDerivative (d : ℕ) (v : Ambient d → ℝ) (x : Ambient d) : Ambient d →L[ℝ] Ambient d :=
  ‖gradient v x‖⁻¹ • (tangentProjection d (normalMap d v x) ∘L rawHessian v x)

def contactMap (d : ℕ) (v : Ambient d → ℝ) (r : ℝ) (x : Ambient d) : Ambient d :=
  x - r • normalMap d v x

theorem normalDerivative_apply (d : ℕ) (v : Ambient d → ℝ) (x a : Ambient d) :
    normalDerivative d v x a = ‖gradient v x‖⁻¹ •
      (rawHessian v x a - inner ℝ (normalMap d v x) (rawHessian v x a) • normalMap d v x) := by
  simp [normalDerivative, tangentProjection]

theorem normalMap_hasFDerivAt (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (x : Ambient d) (hg : gradient v x ≠ 0) :
    HasFDerivAt (normalMap d v) (normalDerivative d v x) x := by
  have hN := (gradient_norm_differentiableAt d v hv x hg).hasFDerivAt
  have hG := ((smooth_gradient d v hv).differentiable (by simp) x).hasFDerivAt
  have hnorm : 0 < ‖gradient v x‖ := norm_pos_iff.mpr hg
  have hInv := (hasDerivAt_inv hnorm.ne').comp_hasFDerivAt x hN
  have hMul := hInv.smul hG
  have heq : gradient v x = ‖gradient v x‖ • normalMap d v x := by
    simp only [normalMap, unitGradient, smul_smul, mul_inv_cancel₀ hnorm.ne', one_smul]
  have hder : ‖gradient v x‖⁻¹ • fderiv ℝ (gradient v) x +
      (-((‖gradient v x‖) ^ 2)⁻¹ • fderiv ℝ (fun z => ‖gradient v z‖) x).smulRight (gradient v x) =
      normalDerivative d v x := by
    ext1 a
    rw [normalDerivative_apply]
    simp only [ContinuousLinearMap.add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    rw [gradient_norm_fderiv_apply d v hv x hg a]
    change ‖gradient v x‖⁻¹ • rawHessian v x a +
      (-((‖gradient v x‖) ^ 2)⁻¹ * inner ℝ (normalMap d v x) (rawHessian v x a)) •
        gradient v x = _
    have hcoeff : (-((‖gradient v x‖) ^ 2)⁻¹ * inner ℝ (normalMap d v x) (rawHessian v x a)) *
        ‖gradient v x‖ = -(‖gradient v x‖⁻¹ * inner ℝ (normalMap d v x) (rawHessian v x a)) := by
      field_simp [hnorm.ne']
      <;> ring
    have hvec : (-((‖gradient v x‖) ^ 2)⁻¹ * inner ℝ (normalMap d v x) (rawHessian v x a)) • gradient v x =
        (-((‖gradient v x‖) ^ 2)⁻¹ * inner ℝ (normalMap d v x) (rawHessian v x a)) •
          (‖gradient v x‖ • normalMap d v x) := congrArg (fun z : Ambient d =>
            (-((‖gradient v x‖) ^ 2)⁻¹ * inner ℝ (normalMap d v x) (rawHessian v x a)) • z) heq
    rw [hvec, smul_smul, hcoeff]
    module
  rw [← hder]
  convert! hMul using 1

theorem normalMap_fderiv (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (x : Ambient d) (hg : gradient v x ≠ 0) :
    fderiv ℝ (normalMap d v) x = normalDerivative d v x :=
  (normalMap_hasFDerivAt d v hv x hg).fderiv

theorem contactMap_hasFDerivAt (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (r : ℝ) (x : Ambient d) (hg : gradient v x ≠ 0) :
    HasFDerivAt (contactMap d v r)
      (ContinuousLinearMap.id ℝ (Ambient d) - r • normalDerivative d v x) x := by
  convert! (hasFDerivAt_id x).sub ((normalMap_hasFDerivAt d v hv x hg).const_smul r) using 1

theorem contactMap_fderiv (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (r : ℝ) (x : Ambient d) (hg : gradient v x ≠ 0) :
    fderiv ℝ (contactMap d v r) x =
      ContinuousLinearMap.id ℝ (Ambient d) - r • normalDerivative d v x :=
  (contactMap_hasFDerivAt d v hv r x hg).fderiv

end HarmonicMeasure.Contact

