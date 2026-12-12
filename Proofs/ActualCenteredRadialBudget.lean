module

public import TruncatedContactEndpoint

@[expose] public section


/-! Literal radial slicing and linear change of variables for the actual
signed contact integral. Finite endpoints, the possible infinite maximal
contact radius, and zero gradients are accounted for before Fubini. -/
noncomputable section
open Set Filter MeasureTheory
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace
namespace HarmonicMeasure.Contact

theorem actual_contact_source_section_integral (m : ℕ) (v ψ : Ambient (m+1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0<v x) (G : ℝ → ℝ) (ε : ℝ) (x : Ambient (m+1)) :
    (∫ r : ℝ, (jointInteriorContactSet (m+1) v).indicator
      (actualTruncatedContactRadialSource m v ψ G ε) (r,x))=
      energyWeight v x*(∫ z in (0 : ℝ)..normalizedContactEndpoint m v x,
        centeredRadialIntegrand m v ψ G ε x z) := by
  have hEq : (fun r : ℝ => (jointInteriorContactSet (m+1) v).indicator
      (actualTruncatedContactRadialSource m v ψ G ε) (r,x))=ᵐ[volume]
      (Ioc (0 : ℝ) (truncatedPhysicalEndpoint m v x)).indicator
        (fun r => actualContactRadialSource m v ψ G ε (r,x)) := by
    filter_upwards [actual_truncated_contact_section_ae_eq m v hv hpos x] with r hr
    by_cases hA : (r,x)∈jointInteriorContactSet (m+1) v
    · have hposr : 0<r := hA.1
      by_cases hR : r≤1
      · by_cases hZ : normalizedRadius m v r x≤2
        · have hs : r∈Ioc (0 : ℝ) (truncatedPhysicalEndpoint m v x) := hr.mp ⟨hA,hR,hZ⟩
          simp [indicator_of_mem hA,actualTruncatedContactRadialSource,normalizedTwoStrip,
            unitRadiusStrip,hposr,hR,hZ,hs]
        · have hs : r∉Ioc (0 : ℝ) (truncatedPhysicalEndpoint m v x) := by
            intro hs;exact hZ (hr.mpr hs).2.2
          simp [indicator_of_mem hA,actualTruncatedContactRadialSource,normalizedTwoStrip,hZ,hs]
      · have hs : r∉Ioc (0 : ℝ) (truncatedPhysicalEndpoint m v x) := by
          intro hs;exact hR (hr.mpr hs).2.1
        simp [indicator_of_mem hA,actualTruncatedContactRadialSource,unitRadiusStrip,hR,hs]
    · have hs : r∉Ioc (0 : ℝ) (truncatedPhysicalEndpoint m v x) := by
        intro hs;exact hA (hr.mpr hs).1
      simp [indicator_of_notMem hA,hs]
  rw [integral_congr_ae hEq,integral_indicator measurableSet_Ioc]
  rw [←intervalIntegral.integral_of_le (truncatedPhysicalEndpoint_nonneg_le_one m v x (hpos x)).1]
  exact actual_radial_source_linear_change m v ψ G ε x (hpos x)

theorem actual_centered_weighted_j_budget (m : ℕ) (v ψ : Ambient (m+1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0<v x) (htrace : ∀ z, 0<hessianTrace v z)
    (P : ℝ) (hbound : ∀ z, v z≤P) (hψ : Continuous ψ) (hψCompact : HasCompactSupport ψ)
    (hψ0 : ∀ y, 0≤ψ y) {G : ℝ → ℝ} (hG : Relaxation.IsWeight G)
    {ε : ℝ} (hε : 0<ε) (hε1 : ε<1) :
    Integrable (fun x => energyWeight v x*(∫ z in (0 : ℝ)..normalizedContactEndpoint m v x,
      centeredRadialIntegrand m v ψ G ε x z)) ∧
      (∫ x, energyWeight v x*(∫ z in (0 : ℝ)..normalizedContactEndpoint m v x,
        centeredRadialIntegrand m v ψ G ε x z))≤(P*(2*G 2))*(∫ y, ψ y) := by
  let μ : Measure (ℝ × Ambient (m+1)) := (volume : Measure ℝ).prod volume
  let A := jointInteriorContactSet (m+1) v
  let f := A.indicator (actualTruncatedContactRadialSource m v ψ G ε)
  have hA : MeasurableSet A := jointInteriorContactSet_measurable (m+1) v hv
  obtain ⟨hI,hBudget⟩ := actual_area_radial_source_budget_truncated m v ψ hv hpos htrace P hbound hψ hψCompact hψ0 hG hε hε1
  have hGlobal : Integrable f μ := (integrable_indicator_iff hA).mpr hI
  have hSections : (fun x => ∫ r : ℝ, f (r,x))=(fun x => energyWeight v x*
      (∫ z in (0 : ℝ)..normalizedContactEndpoint m v x, centeredRadialIntegrand m v ψ G ε x z)) :=
    funext (fun x => actual_contact_source_section_integral m v ψ hv hpos G ε x)
  have hInt := hGlobal.integral_prod_right
  rw [hSections] at hInt
  refine ⟨hInt,?_⟩
  have hFubini : (∫ p, f p ∂μ)=∫ x, energyWeight v x*
      (∫ z in (0 : ℝ)..normalizedContactEndpoint m v x, centeredRadialIntegrand m v ψ G ε x z) := by
    rw [integral_prod_symm f hGlobal,hSections]
  have hIndicator : (∫ p, f p ∂μ)=∫ p in A, actualTruncatedContactRadialSource m v ψ G ε p ∂μ :=
    integral_indicator hA
  exact hFubini.symm.trans hIndicator |>.trans_le hBudget

end HarmonicMeasure.Contact
