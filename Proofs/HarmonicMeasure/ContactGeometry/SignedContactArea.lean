module

public import HarmonicMeasure.ContactGeometry.InteriorJacobian

@[expose] public section


/-! The genuine area formula with the actual signed contact Jacobian.
Its sign and equality with the joint derivative determinant are proved,
so the absolute value is removed without a sign assumption.
-/
noncomputable section
open MeasureTheory Set Filter Matrix
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace BigOperators ENNReal

namespace HarmonicMeasure.Contact

theorem actual_signed_joint_lintegral_change (m : ℕ) (v : Ambient (m + 1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0 < v x) (htrace : ∀ z, 0 < hessianTrace v z)
    (g : ℝ × Ambient (m + 1) → ENNReal) :
    ∫⁻ p in {p : ℝ × Ambient (m + 1) | 0 < p.1}, g p
        ∂((volume : Measure ℝ).prod (volume : Measure (Ambient (m + 1)))) =
      ∫⁻ p in jointInteriorContactSet (m + 1) v,
        ENNReal.ofReal (contactJacobian (m + 1) v p.1 p.2) * g (jointContactMap (m + 1) v p)
        ∂((volume : Measure ℝ).prod (volume : Measure (Ambient (m + 1)))) := by
  have h := jointContactMap_lintegral_change (m + 1) (by omega) v hv htrace g
  apply h.trans
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (jointInteriorContactSet_measurable (m + 1) v hv)] with p hp
  rw [jointContactJacobian_eq_contactJacobian (m + 1) v hv p hp.2.1,
    abs_of_nonneg (actual_interior_contactJacobian_pos m v hv p.2 (hpos p.2) p.1 hp.1 hp.2 htrace).le]

theorem actual_signed_joint_integral_change (m : ℕ) (v : Ambient (m + 1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0 < v x) (htrace : ∀ z, 0 < hessianTrace v z)
    (g : ℝ × Ambient (m + 1) → ℝ)
    (hg : IntegrableOn g {p : ℝ × Ambient (m + 1) | 0 < p.1}
      ((volume : Measure ℝ).prod (volume : Measure (Ambient (m + 1))))) :
    IntegrableOn (fun p => contactJacobian (m + 1) v p.1 p.2 * g (jointContactMap (m + 1) v p))
      (jointInteriorContactSet (m + 1) v)
      ((volume : Measure ℝ).prod (volume : Measure (Ambient (m + 1)))) ∧
    ∫ p in {p : ℝ × Ambient (m + 1) | 0 < p.1}, g p
        ∂((volume : Measure ℝ).prod (volume : Measure (Ambient (m + 1)))) =
      ∫ p in jointInteriorContactSet (m + 1) v,
        contactJacobian (m + 1) v p.1 p.2 * g (jointContactMap (m + 1) v p)
        ∂((volume : Measure ℝ).prod (volume : Measure (Ambient (m + 1)))) := by
  have h := jointContactMap_integral_change (m + 1) (by omega) v hv htrace g hg
  have hAE : (fun p => |jointContactJacobian (m + 1) v p| * g (jointContactMap (m + 1) v p)) =ᵐ[
      ((volume : Measure ℝ).prod (volume : Measure (Ambient (m + 1)))).restrict (jointInteriorContactSet (m + 1) v)]
      (fun p => contactJacobian (m + 1) v p.1 p.2 * g (jointContactMap (m + 1) v p)) := by
    filter_upwards [ae_restrict_mem (jointInteriorContactSet_measurable (m + 1) v hv)] with p hp
    rw [jointContactJacobian_eq_contactJacobian (m + 1) v hv p hp.2.1,
      abs_of_nonneg (actual_interior_contactJacobian_pos m v hv p.2 (hpos p.2) p.1 hp.1 hp.2 htrace).le]
  exact ⟨h.1.congr hAE, h.2.trans (integral_congr_ae hAE)⟩

end HarmonicMeasure.Contact

