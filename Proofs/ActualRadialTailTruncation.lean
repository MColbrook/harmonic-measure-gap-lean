module

public import ActualAreaRadialBudget
public import PhysicalContactEndpoint

@[expose] public section


/-! The literal z>2 contribution is nonnegative on actual contacts, so the
actual signed area budget may be truncated at two. Integrability is kept
explicit and inherited from the proved actual area integral. -/
noncomputable section
open Set Filter MeasureTheory
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace
namespace HarmonicMeasure.Contact

def normalizedTwoStrip (m : ℕ) (v : Ambient (m+1) → ℝ) : Set (ℝ × Ambient (m+1)) :=
  {p | normalizedRadius m v p.1 p.2≤2}

def actualTruncatedContactRadialSource (m : ℕ) (v ψ : Ambient (m+1) → ℝ)
    (G : ℝ → ℝ) (ε : ℝ) : ℝ × Ambient (m+1) → ℝ :=
  (normalizedTwoStrip m v).indicator ((unitRadiusStrip (m+1)).indicator (actualContactRadialSource m v ψ G ε))

theorem normalizedRadius_joint_measurable (m : ℕ) (v : Ambient (m+1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0<v x) :
    Measurable (fun p : ℝ × Ambient (m+1) => normalizedRadius m v p.1 p.2) := by
  have hg : Measurable (fun p : ℝ × Ambient (m+1) => gradient v p.2) :=
    (smooth_gradient (m+1) v hv).continuous.measurable.comp measurable_snd
  have hW : Measurable (fun p : ℝ × Ambient (m+1) => energyWeight v p.2) :=
    (smooth_energyWeight_continuous (m+1) v hv hpos).measurable.comp measurable_snd
  exact (measurable_fst.mul hW).div hg.norm

theorem normalizedTwoStrip_measurable (m : ℕ) (v : Ambient (m+1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0<v x) : MeasurableSet (normalizedTwoStrip m v) :=
  measurableSet_le (normalizedRadius_joint_measurable m v hv hpos) measurable_const

theorem actualContactRadialSource_nonneg_above_two (m : ℕ) (v ψ : Ambient (m+1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0<v x) (htrace : ∀ z, 0<hessianTrace v z)
    (hψ0 : ∀ y, 0≤ψ y) {G : ℝ → ℝ} (hG : Relaxation.IsWeight G)
    {ε : ℝ} (hε : 0<ε) (hε1 : ε<1) (p : ℝ × Ambient (m+1))
    (hp : p∈jointInteriorContactSet (m+1) v) (hz : 2<normalizedRadius m v p.1 p.2) :
    0≤actualContactRadialSource m v ψ G ε p := by
  obtain ⟨R,hrR,hR⟩ := hp.2.2
  have hC := contactRadii_downward_closed (m+1) v p.2 hR hp.1 hrR.le
  have hJ : 0≤actualRadialJ m v p.2 (normalizedRadius m v p.1 p.2) := by
    rw [actualRadialJ_eq_contactJacobian m v p.2 (hpos p.2) hp.2.1 p.1]
    exact actual_contactJacobian_nonneg m v hv p.2 (hpos p.2) hp.2.1 p.1 hC htrace
  have hj : 0≤actualRadialIntegrand m v G ε p.2 (normalizedRadius m v p.1 p.2) :=
    radialIntegrand_fullCutoff_nonneg_above_two hG hε hε1 hz _ _ hJ
  have hW : 0≤energyWeight v p.2 := pointWeight_nonnegative _ _ (hpos p.2)
  unfold actualContactRadialSource
  exact mul_nonneg (mul_nonneg (mul_nonneg (hψ0 _) hW)
    (div_nonneg (norm_nonneg _) (hpos p.2).le)) hj

theorem actual_area_radial_source_budget_truncated (m : ℕ) (v ψ : Ambient (m+1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0<v x) (htrace : ∀ z, 0<hessianTrace v z)
    (P : ℝ) (hbound : ∀ z, v z≤P) (hψ : Continuous ψ) (hψCompact : HasCompactSupport ψ)
    (hψ0 : ∀ y, 0≤ψ y) {G : ℝ → ℝ} (hG : Relaxation.IsWeight G)
    {ε : ℝ} (hε : 0<ε) (hε1 : ε<1) :
    IntegrableOn (actualTruncatedContactRadialSource m v ψ G ε) (jointInteriorContactSet (m+1) v)
      ((volume : Measure ℝ).prod volume) ∧
      (∫ p in jointInteriorContactSet (m+1) v, actualTruncatedContactRadialSource m v ψ G ε p
        ∂((volume : Measure ℝ).prod volume))≤(P*(2*G 2))*(∫ y, ψ y) := by
  obtain ⟨hI,hBudget⟩ := actual_area_radial_source_budget m v ψ hv hpos htrace P hbound hψ hψCompact hψ0 hG hε
  have hTrunc := hI.indicator (normalizedTwoStrip_measurable m v hv hpos)
  have hPoint : ∀ᵐ p ∂(((volume : Measure ℝ).prod (volume : Measure (Ambient (m+1)))).restrict
      (jointInteriorContactSet (m+1) v)),
      actualTruncatedContactRadialSource m v ψ G ε p≤
        (unitRadiusStrip (m+1)).indicator (actualContactRadialSource m v ψ G ε) p := by
    filter_upwards [ae_restrict_mem (jointInteriorContactSet_measurable (m+1) v hv)] with p hp
    by_cases hz : p∈normalizedTwoStrip m v
    · simp only [actualTruncatedContactRadialSource,indicator_of_mem hz,le_refl]
    · rw [actualTruncatedContactRadialSource,indicator_of_notMem hz]
      by_cases hk : p∈unitRadiusStrip (m+1)
      · rw [indicator_of_mem hk]
        exact actualContactRadialSource_nonneg_above_two m v ψ hv hpos htrace hψ0 hG hε hε1 p hp (lt_of_not_ge hz)
      · simp only [indicator_of_notMem hk,le_refl]
  exact ⟨hTrunc,(integral_mono_ae hTrunc hI hPoint).trans hBudget⟩

end HarmonicMeasure.Contact
