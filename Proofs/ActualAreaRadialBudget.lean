module

public import ActualRadialCoordinates

@[expose] public section


/-! The actual signed area formula converts the proved spatial F budget
to the actual contact-coordinate W*g/v*j budget. Signed integrability is
transported from the proved actual derivative; no frame measurability or
geometric upper budget is assumed. -/
noncomputable section
open Set Filter MeasureTheory
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace
namespace HarmonicMeasure.Contact

def unitRadiusStrip (d : ℕ) : Set (ℝ × Ambient d) := Ioc (0 : ℝ) 1 ×ˢ univ

def actualContactRadialSource (m : ℕ) (v ψ : Ambient (m+1) → ℝ) (G : ℝ → ℝ) (ε : ℝ)
    (p : ℝ × Ambient (m+1)) : ℝ :=
  ψ (contactMap (m+1) v p.1 p.2)*energyWeight v p.2*(‖gradient v p.2‖/v p.2)*
    actualRadialIntegrand m v G ε p.2 (normalizedRadius m v p.1 p.2)

theorem actual_area_radial_source_budget (m : ℕ) (v ψ : Ambient (m+1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0<v x) (htrace : ∀ z, 0<hessianTrace v z)
    (P : ℝ) (hbound : ∀ z, v z≤P) (hψ : Continuous ψ) (hψCompact : HasCompactSupport ψ)
    (hψ0 : ∀ y, 0≤ψ y) {G : ℝ → ℝ} (hG : Relaxation.IsWeight G) {ε : ℝ} (hε : 0<ε) :
    IntegrableOn ((unitRadiusStrip (m+1)).indicator (actualContactRadialSource m v ψ G ε))
      (jointInteriorContactSet (m+1) v) ((volume : Measure ℝ).prod volume) ∧
      (∫ p in jointInteriorContactSet (m+1) v,
        (unitRadiusStrip (m+1)).indicator (actualContactRadialSource m v ψ G ε) p
          ∂((volume : Measure ℝ).prod volume))≤(P*(2*G 2))*(∫ y, ψ y) := by
  let μ : Measure (ℝ × Ambient (m+1)) := (volume : Measure ℝ).prod volume
  let K := unitRadiusStrip (m+1)
  let H : Set (ℝ × Ambient (m+1)) := {q | 0<q.1}
  let f : ℝ × Ambient (m+1) → ℝ := fun q => ψ q.2*jointRadialDerivative (m+1) v (fullCutoffWeight G ε) q
  let g := K.indicator f
  have hK : MeasurableSet K := measurableSet_Ioc.prod MeasurableSet.univ
  have hKH : K⊆H := by intro q hq;exact hq.1.1
  obtain ⟨hSpatial,hBudget⟩ := actual_spatial_radialEnvelope_budget m v ψ hv hpos htrace P hbound hψ hψCompact hψ0 hG hε
  have hIOn : IntegrableOn f K μ := by
    change Integrable f (((volume : Measure ℝ).prod (volume : Measure (Ambient (m+1)))).restrict (Ioc (0 : ℝ) 1 ×ˢ univ))
    rw [←Measure.restrict_prod_eq_prod_univ]
    exact hSpatial
  have hGlobal : Integrable g μ := (integrable_indicator_iff hK).mpr hIOn
  have hGH : IntegrableOn g H μ := hGlobal.integrableOn
  have hLeft : (∫ q in H, g q ∂μ)=
      ∫ q, f q ∂((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) := by
    change (∫ q in H, K.indicator f q ∂μ)=_
    rw [integral_indicator hK,Measure.restrict_restrict hK,Set.inter_eq_left.mpr hKH]
    change (∫ q, f q ∂(((volume : Measure ℝ).prod (volume : Measure (Ambient (m+1)))).restrict
      (Ioc (0 : ℝ) 1 ×ˢ univ)))=_
    rw [←Measure.restrict_prod_eq_prod_univ]
  obtain ⟨hJacInt,hArea⟩ := actual_signed_joint_integral_change m v hv hpos htrace g hGH
  have hEq : (fun p => contactJacobian (m+1) v p.1 p.2*g (jointContactMap (m+1) v p))=ᵐ[
      μ.restrict (jointInteriorContactSet (m+1) v)]
      ((unitRadiusStrip (m+1)).indicator (actualContactRadialSource m v ψ G ε)) := by
    rw [EventuallyEq,ae_restrict_iff' (jointInteriorContactSet_measurable (m+1) v hv)]
    filter_upwards [actual_radialDerivative_contact_identity_ae m v hv hpos htrace hG hε] with p hp hpi
    by_cases hkp : p∈K
    · have hkMap : jointContactMap (m+1) v p∈K := by
        simpa only [K,unitRadiusStrip,mem_prod,mem_Ioc,mem_univ,and_true,jointContactMap] using hkp
      change contactJacobian (m+1) v p.1 p.2*(K.indicator f (jointContactMap (m+1) v p))=
        K.indicator (actualContactRadialSource m v ψ G ε) p
      rw [indicator_of_mem hkMap,indicator_of_mem hkp]
      change contactJacobian (m+1) v p.1 p.2*
        (ψ (contactMap (m+1) v p.1 p.2)*jointRadialDerivative (m+1) v (fullCutoffWeight G ε) (jointContactMap (m+1) v p))=_
      calc
        _ = ψ (contactMap (m+1) v p.1 p.2)*(contactJacobian (m+1) v p.1 p.2*
          jointRadialDerivative (m+1) v (fullCutoffWeight G ε) (jointContactMap (m+1) v p)) := by ring
        _ = ψ (contactMap (m+1) v p.1 p.2)*(energyWeight v p.2*(‖gradient v p.2‖/v p.2)*
            actualRadialIntegrand m v G ε p.2 (normalizedRadius m v p.1 p.2)) := by rw [hp hpi]
        _ = _ := by unfold actualContactRadialSource;ring
    · have hkMap : jointContactMap (m+1) v p∉K := by
        intro h
        apply hkp
        simpa only [K,unitRadiusStrip,mem_prod,mem_Ioc,mem_univ,and_true,jointContactMap] using h
      change contactJacobian (m+1) v p.1 p.2*g (jointContactMap (m+1) v p)=
        K.indicator (actualContactRadialSource m v ψ G ε) p
      simp only [g,indicator_of_notMem hkMap,indicator_of_notMem hkp,mul_zero]
  have hPullInt := hJacInt.congr hEq
  have hIntegralEq :
      (∫ p in jointInteriorContactSet (m+1) v, contactJacobian (m+1) v p.1 p.2*g (jointContactMap (m+1) v p) ∂μ)=
      ∫ p in jointInteriorContactSet (m+1) v,
        (unitRadiusStrip (m+1)).indicator (actualContactRadialSource m v ψ G ε) p ∂μ := integral_congr_ae hEq
  refine ⟨hPullInt,?_⟩
  have hBudgetH : (∫ q in H, g q ∂μ)≤(P*(2*G 2))*(∫ y, ψ y) := hLeft.trans_le hBudget
  exact (hIntegralEq.symm.trans hArea.symm).trans_le hBudgetH

end HarmonicMeasure.Contact
