module

public import HarmonicMeasure.ContactGeometry.ContactDeterminant
public import HarmonicMeasure.ContactGeometry.JointContactArea
public import Mathlib.LinearAlgebra.Basis.Prod

@[expose] public section


/-! Exact product-block determinant of the actual joint contact derivative.
This identifies the genuine joint area Jacobian with the genuine fixed-radius
contact Jacobian, before the latter's normalized tangent identification.
-/
noncomputable section
open MeasureTheory Set Filter Matrix
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace BigOperators

namespace HarmonicMeasure.Contact

def blockContactDerivative (d : ℕ) (A : Ambient d →L[ℝ] Ambient d) (u : Ambient d) :
    (ℝ × Ambient d) →L[ℝ] (ℝ × Ambient d) :=
  (ContinuousLinearMap.fst ℝ ℝ (Ambient d)).prod
    (A ∘L ContinuousLinearMap.snd ℝ ℝ (Ambient d) +
      (ContinuousLinearMap.fst ℝ ℝ (Ambient d)).smulRight u)

theorem blockContactDerivative_apply (d : ℕ) (A : Ambient d →L[ℝ] Ambient d)
    (u : Ambient d) (p : ℝ × Ambient d) :
    blockContactDerivative d A u p = (p.1, A p.2 + p.1 • u) := rfl

theorem blockContactDerivative_det (d : ℕ) (A : Ambient d →L[ℝ] Ambient d) (u : Ambient d) :
    (blockContactDerivative d A u).det = A.det := by
  classical
  let b₁ : Module.Basis Unit ℝ ℝ := Module.Basis.singleton Unit ℝ
  let b₂ := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let b := b₁.prod b₂
  let C : Matrix (Fin d) Unit ℝ := fun i _ => b₂.repr u i
  have hM : LinearMap.toMatrix b b (blockContactDerivative d A u).toLinearMap =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 C (LinearMap.toMatrix b₂ b₂ A.toLinearMap) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => simp [LinearMap.toMatrix_apply, b, b₁, b₂, C, blockContactDerivative, Matrix.fromBlocks]
      | inr j => simp [LinearMap.toMatrix_apply, b, b₁, b₂, C, blockContactDerivative, Matrix.fromBlocks]
    | inr i =>
      cases j with
      | inl j => simp [LinearMap.toMatrix_apply, b, b₁, b₂, C, blockContactDerivative, Matrix.fromBlocks]
      | inr j => simp [LinearMap.toMatrix_apply, b, b₁, b₂, C, blockContactDerivative, Matrix.fromBlocks]
  change LinearMap.det (blockContactDerivative d A u).toLinearMap = LinearMap.det A.toLinearMap
  rw [← LinearMap.det_toMatrix b, hM, Matrix.det_fromBlocks_zero₁₂]
  simp [LinearMap.det_toMatrix]

theorem jointContactMap_hasFDerivAt (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (p : ℝ × Ambient d) (hg : gradient v p.2 ≠ 0) :
    HasFDerivAt (jointContactMap d v)
      (blockContactDerivative d (ContinuousLinearMap.id ℝ (Ambient d) - p.1 • normalDerivative d v p.2)
        (-normalMap d v p.2)) p := by
  have hS : HasFDerivAt (Prod.snd : ℝ × Ambient d → Ambient d)
      (ContinuousLinearMap.snd ℝ ℝ (Ambient d)) p := hasFDerivAt_snd
  have hF : HasFDerivAt (Prod.fst : ℝ × Ambient d → ℝ)
      (ContinuousLinearMap.fst ℝ ℝ (Ambient d)) p := hasFDerivAt_fst
  have hn := (normalMap_hasFDerivAt d v hv p.2 hg).comp p hS
  have hm := hF.smul hn
  have hh := hF.prodMk (hS.sub hm)
  have hDeriv : blockContactDerivative d (ContinuousLinearMap.id ℝ (Ambient d) - p.1 • normalDerivative d v p.2)
      (-normalMap d v p.2) =
      (ContinuousLinearMap.fst ℝ ℝ (Ambient d)).prod
        (ContinuousLinearMap.snd ℝ ℝ (Ambient d) -
          (p.1 • normalDerivative d v p.2 ∘L ContinuousLinearMap.snd ℝ ℝ (Ambient d) +
            (ContinuousLinearMap.fst ℝ ℝ (Ambient d)).smulRight (normalMap d v p.2))) := by
    apply ContinuousLinearMap.ext
    intro q
    apply Prod.ext
    · simp [blockContactDerivative]
    · simp only [blockContactDerivative, ContinuousLinearMap.prod_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
        _root_.smul_apply, smul_neg]
      module
  convert! hh.congr_fderiv hDeriv.symm using 1

theorem jointContactJacobian_eq_contactJacobian (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (p : ℝ × Ambient d) (hg : gradient v p.2 ≠ 0) :
    jointContactJacobian d v p = contactJacobian d v p.1 p.2 := by
  unfold jointContactJacobian
  rw [(jointContactMap_hasFDerivAt d v hv p hg).fderiv, blockContactDerivative_det]
  rfl

end HarmonicMeasure.Contact

