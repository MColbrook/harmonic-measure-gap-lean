module

public import ActualAnnularContactTrimming
public import FilterContactTrimLimit
public import WideCutoffTransition
public import RootHeatUpperBound
public import RootExteriorTransition
public import CodedHeatDimension

@[expose] public section


/-! Actual Proposition-5.1 minorant numerator for the literal normalized
coded equilibrium heat family. All contact, trimming, exterior-transition,
heat/source and weight bounds are proved in the imported modules. The true
coded heat asymptotic is applied, rather than supplied as a budget premise.
A genuine adjacent-cylinder lower bound is retained as the separate Lemma2.3
input; its independent Brownian proof is available for final integration. -/
noncomputable section
open Filter Set MeasureTheory Metric
open HarmonicMeasure.SelfSimilar HarmonicMeasure.Contact HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology ContDiff Laplacian BoundedContinuousFunction
namespace HarmonicMeasure.Annular
open Potential
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096
variable {I : Type*} [Fintype I] [Nonempty I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]
variable (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))

theorem actual_root_borel_minorant_numerator_upper (hd : 3≤d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (hInto : ∀ i,S.maps i '' closedBall (0 : Euclidean d) 2⊆ball (0 : Euclidean d) 1)
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (p : ℝ) (hp : 0<p) (hp1 : p≤1)
    (hlower : ∀ i w,p*(S.codedMeasure ν).real (S.attractorCylinder w)≤
      (S.codedMeasure ν).real (S.attractorCylinder (i::w)))
    {s : ℝ≥0} (hExact : IsExactDimensional (S.codedMeasure ν) s)
    (hs : (d : ℝ)-1<(s : ℝ))
    (ψ : Euclidean d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hψBounds : ∀x,0≤ψ x ∧ ψ x≤1)
    (hOne : ∀y∈closedBall (0 : Euclidean d) 2,∀ᶠ x in 𝓝 y,ψ x=1)
    (hSupp : tsupport ψ⊆ball (0 : Euclidean d) 3)
    {G B : ℝ→ℝ} (hG : Relaxation.IsWeight G) (hBm : Measurable B)
    (CB : ℝ) (hCB : 0≤CB) (hBlinear : ∀h,|B h|≤CB*(1+|h|))
    (hLower : ∀h t,Relaxation.EndpointAdmissible (d-1) h t → B h≤Relaxation.endpoint (d-1) G h t)
    (hCutoff : ∃ε0 : ℝ,0<ε0 ∧ ∀ε : ℝ,0<ε → ε<ε0 → ∀h t,
      Relaxation.EndpointAdmissible (d-1) h t →
        -CB*(1+|h|)≤Relaxation.endpoint (d-1) (Relaxation.cutoffWeight G ε) h t) :
    ∀δ : ℝ,0<δ → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      (∫x,(ψ x*energyWeight (normalizedHeatVacancy d S ν [] (ρ^2)) x)*
        B (curvature (normalizedHeatVacancy d S ν [] (ρ^2)) x))/Heat.logScale ρ≤δ := by
  obtain ⟨m,rfl⟩ : ∃m : ℕ,d=m+1 := ⟨d-1,by omega⟩
  have hm : 2 ≤ m := by omega
  let v : ℝ → Euclidean (m+1) → ℝ := fun ρ => normalizedHeatVacancy (m+1) S ν [] (ρ^2)
  have hψ0 : ∀x,0≤ψ x := fun x => (hψBounds x).1
  have hψle : ∀x,ψ x≤1 := fun x => (hψBounds x).2
  have hψoneK : ∀y∈S.attractor,∀ᶠ x in 𝓝 y,ψ x=1 := fun y hy =>
    hOne y (closedBall_subset_closedBall (by norm_num) (hHalf hy))
  have hHeat := Heat.coded_heat_dimension (m+1) S hd ν hcap hE hHalf p hp hp1 hlower
    hExact hs ψ hψ hcψ hψ0 hψle hψoneK
  have hData : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),ContDiff ℝ ∞ (v ρ) ∧ (∀x,0<v ρ x) ∧
      (∀x,0<hessianTrace (v ρ) x) := by
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    change 0<ρ at hρ
    have h := Heat.coded_root_heat_source_data (m+1) S hd ν hcap hE (sq_pos_of_pos hρ)
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  obtain ⟨P,hP,hUpper⟩ := actual_root_heat_uniform_upper (m+1) S hd ν hcap hE
  have hBound : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),∀x,v ρ x≤P := by
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    change 0<ρ at hρ
    exact hUpper (ρ^2) (sq_pos_of_pos hρ)
  obtain ⟨a,b,M,H,ha,hb,hM,hH,hTrans⟩ :=
    actual_root_heat_exterior_transition_bounds (m+1) S hd hHalf ν hcap hE 4 (by norm_num)
  have hSquare : Tendsto (fun ρ : ℝ => ρ^2) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h0 : Tendsto (fun ρ : ℝ => ρ) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [zero_pow (by decide : (2 : ℕ)≠0)] using h0.pow 2
    · filter_upwards [self_mem_nhdsWithin] with ρ hρ
      change 0<ρ at hρ
      exact sq_pos_of_pos hρ
  have hExterior : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),∀x∈cutoffTransitionRegion (m+1) ψ,
      a≤v ρ x ∧ b≤‖gradient (v ρ) x‖ ∧ ‖gradient (v ρ) x‖≤M ∧ ‖rawHessian (v ρ) x‖≤H := by
    filter_upwards [hSquare.eventually hTrans] with ρ hρ
    intro x hx
    have hxE := wide_cutoff_transition_exterior (m+1) ψ hOne hSupp x hx
    exact hρ x hxE.1 hxE.2
  have hEll : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),0<Heat.logScale ρ := by
    filter_upwards [Heat.logScale_tendsto.eventually (eventually_ge_atTop 1)] with ρ hρ
    linarith
  have hLowerM : ∀h t,Relaxation.EndpointAdmissible m h t → B h≤Relaxation.endpoint m G h t := by
    simpa using hLower
  obtain ⟨K,hK⟩ := hG.lipschitz
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hK.continuousOn
  have hGM : ∀z∈Icc (0 : ℝ) 2,G z≤|R| := by
    intro z hz
    have hbR : |G z|≤R := by simpa only [Real.norm_eq_abs] using hR z hz
    exact (le_abs_self _).trans (hbR.trans (le_abs_self R))
  have hTrim := actual_annular_contact_trimming (m+1) S hd hHom hB hHalf hInto ν hcap hE p hp hp1 hlower
    ψ hψ.continuous.measurable hψBounds hcψ
  exact filter_actual_minorant_numerator_upper_of_contact_trimming (𝓝[>] (0 : ℝ)) m hm v ψ hData
    (hψ.of_le (by simp)) hcψ hψ0 1 (by norm_num)
    (fun x => by rw [abs_of_nonneg (hψ0 x)];exact hψle x)
    hG hBm CB |R| hCB (abs_nonneg _) hGM hBlinear hLowerM
    P a b M H hP ha hb hM hH hBound hExterior Heat.logScale hEll Heat.logScale_tendsto
    ((s : ℝ)-((m+1 : ℕ) : ℝ)+2) hHeat.1 hTrim


theorem actual_root_minorant_numerator_upper (hd : 3≤d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (hInto : ∀ i,S.maps i '' closedBall (0 : Euclidean d) 2⊆ball (0 : Euclidean d) 1)
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (p : ℝ) (hp : 0<p) (hp1 : p≤1)
    (hlower : ∀ i w,p*(S.codedMeasure ν).real (S.attractorCylinder w)≤
      (S.codedMeasure ν).real (S.attractorCylinder (i::w)))
    {s : ℝ≥0} (hExact : IsExactDimensional (S.codedMeasure ν) s)
    (hs : (d : ℝ)-1<(s : ℝ))
    (ψ : Euclidean d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hψBounds : ∀x,0≤ψ x ∧ ψ x≤1)
    (hOne : ∀y∈closedBall (0 : Euclidean d) 2,∀ᶠ x in 𝓝 y,ψ x=1)
    (hSupp : tsupport ψ⊆ball (0 : Euclidean d) 3) :
    ∀G B : ℝ→ℝ,Relaxation.IsMinorant (d-1) G B →
      ∀δ : ℝ,0<δ → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
        (∫x,(ψ x*energyWeight (normalizedHeatVacancy d S ν [] (ρ^2)) x)*
          B (curvature (normalizedHeatVacancy d S ν [] (ρ^2)) x))/Heat.logScale ρ≤δ := by
  intro G B hGB
  obtain ⟨CB,hCB,hLinear,hCutoff⟩ := hGB.uniform_bound
  exact actual_root_borel_minorant_numerator_upper d S hd hHom hB hHalf hInto ν hcap hE
    p hp hp1 hlower hExact hs ψ hψ hcψ hψBounds hOne hSupp
    hGB.weight hGB.continuous.measurable CB hCB hLinear hGB.lower hCutoff

end HarmonicMeasure.Annular
