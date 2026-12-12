module

public import HarmonicMeasure.ContactGeometry.JointContactMap
public import HarmonicMeasure.ContactGeometry.ContactArea

@[expose] public section


/-! Actual joint area formula, including almost-everywhere coverage of the
entire positive-radius halfspace. The Jacobian here is the determinant of
the actual joint derivative; its block/tangent matrix identification is a
separate subsequent obligation. Bochner statements carry integrability.
-/
noncomputable section
open MeasureTheory Set Filter
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace ENNReal

namespace HarmonicMeasure.Contact

def jointContactJacobian (d : ℕ) (v : Ambient d → ℝ) (p : ℝ × Ambient d) : ℝ :=
  (fderiv ℝ (jointContactMap d v) p).det

theorem jointContactMap_lintegral_change (d : ℕ) (hd : 0 < d) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (htrace : ∀ z, 0 < hessianTrace v z)
    (g : ℝ × Ambient d → ENNReal) :
    ∫⁻ p in {p : ℝ × Ambient d | 0 < p.1}, g p
        ∂((volume : Measure ℝ).prod (volume : Measure (Ambient d))) =
      ∫⁻ p in jointInteriorContactSet d v,
        ENNReal.ofReal |jointContactJacobian d v p| * g (jointContactMap d v p)
        ∂((volume : Measure ℝ).prod (volume : Measure (Ambient d))) := by
  let μ : Measure (ℝ × Ambient d) := (volume : Measure ℝ).prod (volume : Measure (Ambient d))
  have hset : (jointContactMap d v '' jointInteriorContactSet d v) =ᵐ[μ]
      {p : ℝ × Ambient d | 0 < p.1} := by
    filter_upwards [jointContactMap_image_ae d hd v hv htrace] with p hp
    exact propext hp
  have hder : ∀ p ∈ jointInteriorContactSet d v,
      HasFDerivWithinAt (jointContactMap d v) (fderiv ℝ (jointContactMap d v) p)
        (jointInteriorContactSet d v) p := by
    intro p hp
    exact (jointContactMap_differentiableAt d v hv p hp.2.1).hasFDerivAt.hasFDerivWithinAt
  change ∫⁻ p, g p ∂μ.restrict {p : ℝ × Ambient d | 0 < p.1} = _
  rw [← Measure.restrict_congr_set hset]
  exact lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := μ)
    (jointInteriorContactSet_measurable d v hv) hder (jointContactMap_injectiveOn d v hv htrace) g

theorem jointContactMap_integrable_change_iff (d : ℕ) (hd : 0 < d) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (htrace : ∀ z, 0 < hessianTrace v z)
    (g : ℝ × Ambient d → ℝ) :
    IntegrableOn g {p : ℝ × Ambient d | 0 < p.1}
      ((volume : Measure ℝ).prod (volume : Measure (Ambient d))) ↔
      IntegrableOn (fun p => |jointContactJacobian d v p| * g (jointContactMap d v p))
        (jointInteriorContactSet d v) ((volume : Measure ℝ).prod (volume : Measure (Ambient d))) := by
  let μ : Measure (ℝ × Ambient d) := (volume : Measure ℝ).prod (volume : Measure (Ambient d))
  have hset : (jointContactMap d v '' jointInteriorContactSet d v) =ᵐ[μ]
      {p : ℝ × Ambient d | 0 < p.1} := by
    filter_upwards [jointContactMap_image_ae d hd v hv htrace] with p hp
    exact propext hp
  have hder : ∀ p ∈ jointInteriorContactSet d v,
      HasFDerivWithinAt (jointContactMap d v) (fderiv ℝ (jointContactMap d v) p)
        (jointInteriorContactSet d v) p := by
    intro p hp
    exact (jointContactMap_differentiableAt d v hv p hp.2.1).hasFDerivAt.hasFDerivWithinAt
  change Integrable g (μ.restrict {p : ℝ × Ambient d | 0 < p.1}) ↔ _
  rw [← Measure.restrict_congr_set hset]
  exact integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (μ := μ)
    (jointInteriorContactSet_measurable d v hv) hder (jointContactMap_injectiveOn d v hv htrace) g

theorem jointContactMap_integral_change (d : ℕ) (hd : 0 < d) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (htrace : ∀ z, 0 < hessianTrace v z)
    (g : ℝ × Ambient d → ℝ)
    (hg : IntegrableOn g {p : ℝ × Ambient d | 0 < p.1}
      ((volume : Measure ℝ).prod (volume : Measure (Ambient d)))) :
    IntegrableOn (fun p => |jointContactJacobian d v p| * g (jointContactMap d v p))
      (jointInteriorContactSet d v) ((volume : Measure ℝ).prod (volume : Measure (Ambient d))) ∧
    ∫ p in {p : ℝ × Ambient d | 0 < p.1}, g p
        ∂((volume : Measure ℝ).prod (volume : Measure (Ambient d))) =
      ∫ p in jointInteriorContactSet d v,
        |jointContactJacobian d v p| * g (jointContactMap d v p)
        ∂((volume : Measure ℝ).prod (volume : Measure (Ambient d))) := by
  refine ⟨(jointContactMap_integrable_change_iff d hd v hv htrace g).mp hg, ?_⟩
  let μ : Measure (ℝ × Ambient d) := (volume : Measure ℝ).prod (volume : Measure (Ambient d))
  have hset : (jointContactMap d v '' jointInteriorContactSet d v) =ᵐ[μ]
      {p : ℝ × Ambient d | 0 < p.1} := by
    filter_upwards [jointContactMap_image_ae d hd v hv htrace] with p hp
    exact propext hp
  have hder : ∀ p ∈ jointInteriorContactSet d v,
      HasFDerivWithinAt (jointContactMap d v) (fderiv ℝ (jointContactMap d v) p)
        (jointInteriorContactSet d v) p := by
    intro p hp
    exact (jointContactMap_differentiableAt d v hv p hp.2.1).hasFDerivAt.hasFDerivWithinAt
  change ∫ p, g p ∂μ.restrict {p : ℝ × Ambient d | 0 < p.1} = _
  rw [← Measure.restrict_congr_set hset]
  exact integral_image_eq_integral_abs_det_fderiv_smul (μ := μ)
    (jointInteriorContactSet_measurable d v hv) hder (jointContactMap_injectiveOn d v hv htrace) g

end HarmonicMeasure.Contact

