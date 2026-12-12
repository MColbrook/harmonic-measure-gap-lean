module

public import NewtonianOffSource
public import CompactSourceJetBounds

@[expose] public section


/-! Derivative bounds for the literal ENNReal Newtonian potential, uniform
before the choice of its compactly carried probability source. The bounds
come from the globally smooth cut kernel and actual differentiated integrals. -/
noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology
namespace HarmonicMeasure.Potential
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

theorem cutNewtonianPotential_uniform_C3 (d : ℕ) {δ : ℝ} (hδ : 0<δ)
    (A K : Set (Euclidean d)) (hA : IsCompact A) (hK : IsCompact K) :
    ∃ C : ℝ,0<C ∧ ∀ (μ : Measure (Euclidean d)),IsProbabilityMeasure μ → μ Kᶜ=0 → ∀ x∈A,
      ‖cutNewtonianPotential d δ μ x‖≤C ∧ ‖fderiv ℝ (cutNewtonianPotential d δ μ) x‖≤C ∧
      ‖fderiv ℝ (fderiv ℝ (cutNewtonianPotential d δ μ)) x‖≤C ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (cutNewtonianPotential d δ μ))) x‖≤C := by
  exact Annular.uniform_compact_source_C3_bound
    (fun p : Euclidean d × Euclidean d => cutNewtonianProfile d δ (p.1-p.2))
    ((cutNewtonianProfile_contDiff d hδ).comp (contDiff_fst.sub contDiff_snd)) A K hA hK

theorem newtonianPotential_uniform_C3_of_separated (d : ℕ) (hd : 3≤d)
    {δ : ℝ} (hδ : 0<δ) (A U K : Set (Euclidean d))
    (hA : IsCompact A) (hK : IsCompact K) (hU : IsOpen U) (hAU : A⊆U)
    (hsep : ∀ x∈U,∀ y∈K,2*δ≤‖x-y‖) :
    ∃ C : ℝ,0<C ∧ ∀ (μ : Measure (Euclidean d)),IsProbabilityMeasure μ → μ Kᶜ=0 → ∀ x∈A,
      ‖(newtonianPotential d μ x).toReal‖≤C ∧
      ‖fderiv ℝ (fun z => (newtonianPotential d μ z).toReal) x‖≤C ∧
      ‖fderiv ℝ (fderiv ℝ (fun z => (newtonianPotential d μ z).toReal)) x‖≤C ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => (newtonianPotential d μ z).toReal))) x‖≤C := by
  obtain ⟨C,hC,hbound⟩ := cutNewtonianPotential_uniform_C3 d hδ A K hA hK
  refine ⟨C,hC,?_⟩
  intro μ hprob hμ x hx
  letI : IsProbabilityMeasure μ := hprob
  have he : (fun z => (newtonianPotential d μ z).toReal)=ᶠ[𝓝 x] cutNewtonianPotential d δ μ := by
    filter_upwards [hU.mem_nhds (hAU hx)] with z hz
    exact (newtonianPotential_eq_of_separated d hd hδ μ K hK hμ z (hsep z hz)).2.2
  have h₀ := he.eq_of_nhds
  have h₁ := he.fderiv_eq (𝕜 := ℝ)
  have h₂ := (he.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  have h₃ := ((he.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  rw [h₀,h₁,h₂,h₃]
  exact hbound μ hprob hμ x hx

end HarmonicMeasure.Potential
