module

public import HarmonicMeasure.ContactGeometry.ContactEndpoint
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section


/-! Genuine change of variables for the actual contact map on its measurable
interior contact set. Its derivative and injectivity are proved in this
component. Both an extended nonnegative integral identity and an explicit
Bochner integrability-preserving identity are provided.
-/
noncomputable section
open MeasureTheory Set Filter
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace ENNReal

namespace HarmonicMeasure.Contact

def contactJacobian (d : ℕ) (v : Ambient d → ℝ) (r : ℝ) (x : Ambient d) : ℝ :=
  (ContinuousLinearMap.id ℝ (Ambient d) - r • normalDerivative d v x).det

theorem contactJacobian_eq_det_fderiv (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (r : ℝ) (x : Ambient d) (hg : gradient v x ≠ 0) :
    contactJacobian d v r x = (fderiv ℝ (contactMap d v r) x).det := by
  rw [contactMap_fderiv d v hv r x hg]
  rfl

theorem contactMap_lintegral_change (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (r : ℝ) (hr : 0 < r) (htrace : ∀ z, 0 < hessianTrace v z)
    (g : Ambient d → ENNReal) :
    ∫⁻ y in contactMap d v r '' interiorContactSet d v r, g y ∂volume =
      ∫⁻ x in interiorContactSet d v r,
        ENNReal.ofReal |contactJacobian d v r x| * g (contactMap d v r x) ∂volume := by
  have hs := interiorContactSet_measurable d v hv r hr.le
  have hder : ∀ x ∈ interiorContactSet d v r,
      HasFDerivWithinAt (contactMap d v r)
        (ContinuousLinearMap.id ℝ (Ambient d) - r • normalDerivative d v x) (interiorContactSet d v r) x := by
    intro x hx
    exact (contactMap_hasFDerivAt d v hv r x hx.1).hasFDerivWithinAt
  exact lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := volume) hs hder
    (contactMap_injectiveOn_interiorContactSet d v hv r hr htrace) g

theorem contactMap_integrableOn_image_iff (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (r : ℝ) (hr : 0 < r) (htrace : ∀ z, 0 < hessianTrace v z)
    (g : Ambient d → ℝ) :
    IntegrableOn g (contactMap d v r '' interiorContactSet d v r) volume ↔
      IntegrableOn (fun x => |contactJacobian d v r x| * g (contactMap d v r x))
        (interiorContactSet d v r) volume := by
  have hs := interiorContactSet_measurable d v hv r hr.le
  have hder : ∀ x ∈ interiorContactSet d v r,
      HasFDerivWithinAt (contactMap d v r)
        (ContinuousLinearMap.id ℝ (Ambient d) - r • normalDerivative d v x) (interiorContactSet d v r) x := by
    intro x hx
    exact (contactMap_hasFDerivAt d v hv r x hx.1).hasFDerivWithinAt
  exact integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (μ := volume) hs hder
    (contactMap_injectiveOn_interiorContactSet d v hv r hr htrace) g

theorem contactMap_integral_change (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (r : ℝ) (hr : 0 < r) (htrace : ∀ z, 0 < hessianTrace v z)
    (g : Ambient d → ℝ)
    (hg : IntegrableOn g (contactMap d v r '' interiorContactSet d v r) volume) :
    IntegrableOn (fun x => |contactJacobian d v r x| * g (contactMap d v r x))
      (interiorContactSet d v r) volume ∧
    ∫ y in contactMap d v r '' interiorContactSet d v r, g y ∂volume =
      ∫ x in interiorContactSet d v r,
        |contactJacobian d v r x| * g (contactMap d v r x) ∂volume := by
  refine ⟨(contactMap_integrableOn_image_iff d v hv r hr htrace g).mp hg, ?_⟩
  have hs := interiorContactSet_measurable d v hv r hr.le
  have hder : ∀ x ∈ interiorContactSet d v r,
      HasFDerivWithinAt (contactMap d v r)
        (ContinuousLinearMap.id ℝ (Ambient d) - r • normalDerivative d v x) (interiorContactSet d v r) x := by
    intro x hx
    exact (contactMap_hasFDerivAt d v hv r x hx.1).hasFDerivWithinAt
  exact integral_image_eq_integral_abs_det_fderiv_smul (μ := volume) hs hder
    (contactMap_injectiveOn_interiorContactSet d v hv r hr htrace) g

end HarmonicMeasure.Contact

