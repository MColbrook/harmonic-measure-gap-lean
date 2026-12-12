module

public import ActualRootMinorantGeneral
public import Mathlib.Topology.Instances.EReal.Lemmas
public import CodedCanonicalPrefix
public import CanonicalSelfSimilarDimension

@[expose] public section


/-!
Proposition 5.1 for the equilibrium law and a Borel minorant. A compactly supported smooth cutoff equals one near the parent ball. The conclusion bounds the extended-real upper limit for the normalised heat vacancy.
-/
noncomputable section
open Filter Set MeasureTheory Metric
open HarmonicMeasure.SelfSimilar HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace
namespace HarmonicMeasure.Annular
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096
variable {I : Type*} [Fintype I] [Nonempty I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]
variable (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))

theorem canonical_paper_borel_minorant (hd : 3 ≤ d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Euclidean d) 2 ⊆ S.carrier)
    (hHalf : S.attractor ⊆ closedBall (0 : Euclidean d) (1/2))
    (hInto : ∀ i,S.maps i '' closedBall (0 : Euclidean d) 2 ⊆ ball (0 : Euclidean d) 1)
    (hcap : newtonianCapacityOn d S.attractor ≠ 0)
    {s : NNReal} (hExact : IsExactDimensional
      (canonicalEquilibriumProbability d hd S.attractor S.attractor_compact hcap : Measure (Euclidean d)) s)
    (hs : (d : ℝ)-1 < (s : ℝ))
    (ψ : Euclidean d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hψBounds : ∀ x,0 ≤ ψ x ∧ ψ x ≤ 1)
    (hOne : ∀ y∈closedBall (0 : Euclidean d) 1,∀ᶠ x in 𝓝 y,ψ x=1)
    {G B : ℝ→ℝ} (hG : Relaxation.IsWeight G) (hBm : Measurable B)
    (CB : ℝ) (hCB : 0 ≤ CB) (hBlinear : ∀ h,|B h| ≤ CB*(1+|h|))
    (hLower : ∀ h t,Relaxation.EndpointAdmissible (d-1) h t →
      B h ≤ Relaxation.endpoint (d-1) G h t)
    (hCutoff : ∃ ε0 : ℝ,0 < ε0 ∧ ∀ ε : ℝ,0 < ε → ε < ε0 → ∀ h t,
      Relaxation.EndpointAdmissible (d-1) h t →
        -CB*(1+|h|) ≤ Relaxation.endpoint (d-1) (Relaxation.cutoffWeight G ε) h t) :
    let e := canonicalCapacitaryMeasure d hd S.attractor S.attractor_compact
    let v := fun t x => (newtonianCapacityOn d S.attractor).toReal⁻¹ * Heat.vacancy d e t x
    let N := fun ρ : ℝ =>
      (∫ x,(ψ x*energyWeight (v (ρ^2)) x)*B (curvature (v (ρ^2)) x))/Heat.logScale ρ
    (∀ δ : ℝ,0 < δ → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),N ρ ≤ δ) ∧
      limsup (fun ρ : ℝ => (N ρ : EReal)) (𝓝[>] (0 : ℝ)) ≤ 0 := by
  let e := canonicalCapacitaryMeasure d hd S.attractor S.attractor_compact
  let v : ℝ → Euclidean d → ℝ := fun t x =>
    (newtonianCapacityOn d S.attractor).toReal⁻¹ * Heat.vacancy d e t x
  let N : ℝ→ℝ := fun ρ =>
    (∫ x,(ψ x*energyWeight (v (ρ^2)) x)*B (curvature (v (ρ^2)) x))/Heat.logScale ρ
  change (∀ δ : ℝ,0 < δ → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),N ρ ≤ δ) ∧
    limsup (fun ρ : ℝ => (N ρ : EReal)) (𝓝[>] (0 : ℝ)) ≤ 0
  let μ : Measure (Euclidean d) := canonicalEquilibriumProbability d hd S.attractor S.attractor_compact hcap
  let ν : Measure (ℕ→I) := S.symbolicMeasure μ
  have hfull : μ S.attractorᶜ=0 := canonicalEquilibriumProbability_carried d hd _ _ _
  have hCode : S.codedMeasure ν=μ := S.codedMeasure_symbolicMeasure μ hfull
  letI : IsProbabilityMeasure ν := S.symbolicMeasure_isProbability μ hfull
  have hI : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹ := by
    rw [hCode]
    exact canonicalEquilibriumProbability_energy d hd _ _ _
  have hInto1 : ∀ i,MapsTo (S.maps i) (closedBall (0 : Euclidean d) 1) (closedBall 0 1) := by
    intro i x hx
    exact ball_subset_closedBall (hInto i ⟨x,closedBall_subset_closedBall (by norm_num) hx,rfl⟩)
  obtain ⟨p,hp,hp1,hLowerMass⟩ := Heat.coded_minimizer_uniform_child_mass_lower_bound d hd S hHom
    hB hHalf hInto1 hcap ν hI
  have hExactν : IsExactDimensional (S.codedMeasure ν) s := by rw [hCode];exact hExact
  have hResult := actual_root_borel_minorant_numerator_upper_large_cutoff d S hd hHom hB hHalf hInto
    ν hcap hI p hp hp1 hLowerMass hExactν hs ψ hψ hcψ hψBounds hOne hG hBm CB hCB hBlinear hLower hCutoff
  have hFun (ρ : ℝ) (hρ : 0 < ρ) : normalizedHeatVacancy d S ν [] (ρ^2)=v (ρ^2) :=
    funext fun x => (Heat.coded_root_heat_eq_canonical_normalization d S hd ν hcap hI (sq_pos_of_pos hρ) x).2
  have hEvent : ∀ δ : ℝ,0 < δ → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),N ρ ≤ δ := by
    intro δ hδ
    filter_upwards [hResult δ hδ,self_mem_nhdsWithin] with ρ hr hρ
    change 0 < ρ at hρ
    rw [hFun ρ hρ] at hr
    exact hr
  refine ⟨hEvent,?_⟩
  have hL (δ : ℝ) (hδ : 0 < δ) :
      limsup (fun ρ : ℝ => (N ρ : EReal)) (𝓝[>] (0 : ℝ)) ≤ (δ : EReal) := by
    apply limsup_le_of_le (by isBoundedDefault)
    exact (hEvent δ hδ).mono (fun ρ hr => by exact_mod_cast hr)
  let seq : ℕ→ℝ := fun n => ((n : ℝ)+1)⁻¹
  have htR : Tendsto seq atTop (𝓝 0) := by
    simpa only [seq,one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ => 1/((n : ℝ)+1)) atTop (𝓝 0))
  have htE : Tendsto (fun n : ℕ => (seq n : EReal)) atTop (𝓝 0) := by
    simpa using EReal.tendsto_coe.mpr htR
  have hBound : ∀ᶠ n : ℕ in atTop,
      limsup (fun ρ : ℝ => (N ρ : EReal)) (𝓝[>] (0 : ℝ)) ≤ (seq n : EReal) :=
    Eventually.of_forall fun n => hL (seq n) (inv_pos.mpr (by positivity))
  exact isClosed_Ici.mem_of_tendsto htE hBound

end HarmonicMeasure.Annular
