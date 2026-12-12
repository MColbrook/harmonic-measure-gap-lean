module

public import HarmonicMeasure.ContactGeometry.InteriorJacobian
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section


/-! A genuinely constructed local smooth inverse for the joint contact map
at every interior contact. Invertibility is derived from the actual positive
Jacobian, not assumed. Identification with actual maximizers follows from
compact argmax stability in the subsequent module.
-/
noncomputable section
open Set Filter MeasureTheory
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace

namespace HarmonicMeasure.Contact

theorem exists_product_continuousEquiv_of_det_ne_zero (d : ℕ)
    (A : (ℝ × Ambient d) →L[ℝ] (ℝ × Ambient d)) (hdet : A.det ≠ 0) :
    ∃ e : (ℝ × Ambient d) ≃L[ℝ] (ℝ × Ambient d), e.toContinuousLinearMap = A := by
  let hU : IsUnit A.toLinearMap.det := isUnit_iff_ne_zero.mpr hdet
  let eL := LinearMap.equivOfIsUnitDet (f := A.toLinearMap) hU
  let e := eL.toContinuousLinearEquiv
  refine ⟨e, ?_⟩
  apply ContinuousLinearMap.ext
  intro p
  exact LinearMap.equivOfIsUnitDet_apply hU p

theorem exists_joint_contact_localInverse (m : ℕ) (v : Ambient (m + 1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (p : ℝ × Ambient (m + 1)) (hpos : 0 < v p.2)
    (hr : 0 < p.1) (hx : p.2 ∈ interiorContactSet (m + 1) v p.1)
    (htrace : ∀ z, 0 < hessianTrace v z) :
    ∃ (e : (ℝ × Ambient (m + 1)) ≃L[ℝ] (ℝ × Ambient (m + 1)))
      (ι : (ℝ × Ambient (m + 1)) → (ℝ × Ambient (m + 1))),
      e.toContinuousLinearMap = fderiv ℝ (jointContactMap (m + 1) v) p ∧
      ι (jointContactMap (m + 1) v p) = p ∧
      ContDiffAt ℝ ∞ ι (jointContactMap (m + 1) v p) ∧
      HasFDerivAt ι e.symm.toContinuousLinearMap (jointContactMap (m + 1) v p) ∧
      (∀ᶠ q in 𝓝 p, ι (jointContactMap (m + 1) v q) = q) ∧
      (∀ᶠ q in 𝓝 (jointContactMap (m + 1) v p), jointContactMap (m + 1) v (ι q) = q) := by
  have hJ := actual_interior_contactJacobian_pos m v hv p.2 hpos p.1 hr hx htrace
  have hdet : (fderiv ℝ (jointContactMap (m + 1) v) p).det ≠ 0 := by
    change jointContactJacobian (m + 1) v p ≠ 0
    rw [jointContactJacobian_eq_contactJacobian (m + 1) v hv p hx.1]
    exact hJ.ne'
  obtain ⟨e, he⟩ := exists_product_continuousEquiv_of_det_ne_zero (m + 1)
    (fderiv ℝ (jointContactMap (m + 1) v) p) hdet
  have hD : HasFDerivAt (jointContactMap (m + 1) v) e.toContinuousLinearMap p := by
    rw [he]
    exact (jointContactMap_differentiableAt (m + 1) v hv p hx.1).hasFDerivAt
  have hC := jointContactMap_contDiffAt (m + 1) v hv p hx.1
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hS := hC.hasStrictFDerivAt' hD hn
  let ι := hC.localInverse hD hn
  refine ⟨e, ι, he, hC.localInverse_apply_image hD hn, hC.to_localInverse hD hn, ?_, ?_, ?_⟩
  · exact hS.to_localInverse.hasFDerivAt
  · exact hS.eventually_left_inverse
  · exact hS.eventually_right_inverse

end HarmonicMeasure.Contact

