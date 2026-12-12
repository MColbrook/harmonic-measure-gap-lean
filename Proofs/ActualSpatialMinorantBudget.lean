module

public import ActualBorelMinorantIntegration

@[expose] public section


/-! Actual good/bad spatial minorant budget. All signed integrability and
the actual weighted-j source upper bound are proved. The remaining natural
good-region hypotheses concern actual Hessian ratios and genuine contact
balls; no desired scalar expectation or source integral inequality is input. -/
noncomputable section
open Set Filter MeasureTheory
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace
namespace HarmonicMeasure.Contact

theorem exists_actual_spatial_minorant_budget (m : ℕ) (hm : 2≤m)
    (ψ : Ambient (m+1) → ℝ) (hψ : ContDiff ℝ 1 ψ) (hψCompact : HasCompactSupport ψ)
    (hψ0 : ∀ x,0≤ψ x) (U : ℝ) (hU : 0≤U) (hψU : ∀ x,|ψ x|≤U)
    {G B : ℝ → ℝ} (hG : Relaxation.IsWeight G) (hBm : Measurable B)
    (CB MG : ℝ) (hCB : 0≤CB) (hMG : 0≤MG) (hGM : ∀ z∈Icc (0 : ℝ) 2,G z≤MG)
    (hB : ∀ h,|B h|≤CB*(1+|h|))
    (hminor : ∀ h t,Relaxation.EndpointAdmissible m h t → B h≤Relaxation.endpoint m G h t)
    (P a b M H L x₀ γ : ℝ) (hP : 0<P) (ha : 0<a) (hb : 0<b)
    (hM : 0≤M) (hH : 0≤H) (hL : 0≤L) (hx : 0<x₀) (hx2 : x₀≤2) (hγ : 0<γ) :
    ∃ ε A₀ : ℝ,0<ε ∧ ε<1 ∧ 0≤A₀ ∧
      ∀ (v : Ambient (m+1) → ℝ),ContDiff ℝ ∞ v → (∀ x,0<v x) →
        (∀ x,0<hessianTrace v x) → (∀ x,v x≤P) →
        (∀ x∈cutoffTransitionRegion (m+1) ψ,
          a≤v x ∧ b≤‖gradient v x‖ ∧ ‖gradient v x‖≤M ∧ ‖rawHessian v x‖≤H) →
        ∀ A : Set (Ambient (m+1)),MeasurableSet A →
          (∀ x∈A,gradient v x≠0 ∧ ‖rawHessian v x‖/energyWeight v x≤L ∧
            ∃ r : ℝ,r∈contactRadii (m+1) v x ∧ r≤1 ∧ x₀≤r*‖gradient v x‖/v x) →
          (∫ x,(ψ x*energyWeight v x)*B (curvature v x))≤
            A₀+γ*(∫ x,ψ x*energyWeight v x)+(2*CB+MG*3^m)*
              (∫ x in Aᶜ,(ψ x*energyWeight v x)*(1+|curvature v x|)) := by
  obtain ⟨ε₀,hε₀,hGood⟩ := exists_uniform_actual_contact_minorant_cutoff m hm hG CB MG L x₀ γ
    hCB hMG hL hx hx2 hγ hGM hB hminor
  let ε := min (ε₀/2) (1/2)
  have hε : 0<ε := lt_min (half_pos hε₀) (by norm_num)
  have hεlt : ε<ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
  have hε1 : ε<1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨C,hC,hUpper⟩ := actual_literal_weighted_j_upper_budget m ψ hψ hψCompact hψ0 U hU hψU hG hε hε1
    P a b M H hP ha hb hM hH
  let A₀ := (P*(2*G 2))*(∫ x,ψ x)+C
  have hG2 : 0≤G 2 := hG.nonnegative 2 (by norm_num)
  have hψI : 0≤∫ x,ψ x := integral_nonneg hψ0
  have hA₀ : 0≤A₀ := by dsimp [A₀];positivity
  refine ⟨ε,A₀,hε,hε1,hA₀,?_⟩
  intro v hv hpos htrace hbound hExterior A hA hActualGood
  obtain ⟨hI,hBudget⟩ := hUpper v hv hpos htrace hbound hExterior
  have hw := cutoff_weight_integrable (m+1) v ψ hv hpos hψ.continuous hψCompact
  have hwb := actual_borel_minorant_numerator_integrable (m+1) v ψ hv hpos hψ.continuous hψCompact hψ0 B hBm CB hCB hB
  have hProfile := actual_weighted_firstMomentProfile_integrable (m+1) v ψ hv hpos hψ.continuous hψCompact hψ0
  have hgood : ∀ᵐ x : Ambient (m+1) ∂volume,x∈A → B (curvature v x)-γ≤
      ∫ z in (0 : ℝ)..normalizedContactEndpoint m v x,literalActualRadialIntegrand m v G ε x z := by
    exact ae_of_all _ fun x hxA =>
      hGood ε hε hεlt v hv hpos htrace x (hActualGood x hxA).1
        (hActualGood x hxA).2.1 (hActualGood x hxA).2.2
  have hbad : ∀ᵐ x : Ambient (m+1) ∂volume,x∉A →
      B (curvature v x)-(2*CB+MG*3^m)*(1+|curvature v x|)≤
        ∫ z in (0 : ℝ)..normalizedContactEndpoint m v x,literalActualRadialIntegrand m v G ε x z := by
    apply ae_of_all
    intro x hxA
    have hb := (abs_le.mp (hB (curvature v x))).2
    have hl := actual_contact_radial_global_lower m hm v hv hpos htrace x hG CB MG hCB hMG hGM hB hminor ε hε
    nlinarith
  have h := integral_minorant_le_source_add_good_bad_error volume
    (fun x => ψ x*energyWeight v x) (fun x => B (curvature v x))
    (fun x => ∫ z in (0 : ℝ)..normalizedContactEndpoint m v x,literalActualRadialIntegrand m v G ε x z)
    (curvature v) A hA γ (2*CB+MG*3^m) hγ.le (by positivity)
    hw hwb hI hProfile
    (ae_of_all _ fun x => mul_nonneg (hψ0 x) (pointWeight_nonnegative _ _ (hpos x))) hgood hbad
  dsimp only [A₀]
  linarith

end HarmonicMeasure.Contact
