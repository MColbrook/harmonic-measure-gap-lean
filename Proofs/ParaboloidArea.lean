module

public import SurjectiveJacobian
public import ParaboloidContact

@[expose] public section


/-! The weighted area comparison for the literal supporting-paraboloid map. -/
noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set InnerProductSpace
open HarmonicMeasure.Reduction HarmonicMeasure.Analytic
open scoped Topology ENNReal ContDiff InnerProductSpace
namespace HarmonicMeasure.Contact

theorem paraboloid_weighted_area (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x,0<v x) (P : ℝ) (hP : 0≤P)
    (hbound : ∀ x,v x≤P) {α : ℝ} (hα : 0<α)
    (ψ : Ambient d → ℝ≥0∞) (hψ : Measurable ψ) :
    (∫⁻ y,ψ y)≤∫⁻ x in paraboloidAdmissible d v α,
      ENNReal.ofReal |(1-α⁻¹ • rawHessian v x).det| *ψ (paraboloidMap d v α x) := by
  have hf := (paraboloidMap_continuous d v hv α).measurable
  have hj : Continuous (fun x => (1-α⁻¹ • rawHessian v x).det) :=
    ContinuousLinearMap.continuous_det.comp (continuous_const.sub ((smooth_rawHessian_continuous d v hv).const_smul α⁻¹))
  exact lintegral_le_surjective_jacobian volume _
    (isClosed_paraboloidAdmissible d v hv hpos α).measurableSet _ hf _
    (fun x _ => (paraboloidMap_hasFDerivAt d v hv α x).hasFDerivWithinAt)
    (paraboloidMap_image_admissible d v hv hpos P hP hbound hα)
    (hj.abs.measurable.ennreal_ofReal) ψ hψ

end HarmonicMeasure.Contact
