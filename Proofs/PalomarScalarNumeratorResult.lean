module

public import PalomarAnalyticResults
public import PalomarScalarContracts
public import PalomarERealNumerator

@[expose] public section

set_option backward.proofsInPublic true


/-! Proposition5.1 for the compact literal specification. The minorant is
Borel and has precisely the source endpoint/cutoff bound. The actual
canonical symbolic law and child mass are constructed, not assumed. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.SelfSimilar
open scoped ENNReal NNReal Topology InnerProductSpace ContDiff
namespace PalomarHarmonic.Proofs

theorem proposition_5_1 (d : ℕ) (hd : 3 ≤ d) (S : IFS d) (hg : Geometry S 1 2)
    (hcap : capacity d S.K ≠ 0) (s : NNReal)
    (he : ExactDim (mu d hd S.K S.compact hcap : Measure (E d)) s) (hs : (d : ℝ)-1 < (s : ℝ))
    (ψ : E d→ℝ) (hψ : Test ψ) (hone : ∀ y∈closedBall (0 : E d) 1,∀ᶠ x in 𝓝 y,ψ x=1)
    (G B : ℝ→ℝ) (hG : IsWeight G) (hB : Measurable B) (C : ℝ) (hC : 0 ≤ C)
    (hlinear : ∀ h,|B h| ≤ C*(1+|h|))
    (hlower : ∀ h t,admissible (d-1) h t → B h ≤ endpoint (d-1) G h t)
    (hcutoff : ∃ ε0 : ℝ,0 < ε0 ∧ ∀ ε : ℝ,0 < ε → ε < ε0 → ∀ h t,
      admissible (d-1) h t → -C*(1+|h|) ≤ endpoint (d-1) (cutoffWeight G ε) h t) :
  let μ : Measure (E d) := mu d hd S.K S.compact hcap
  let N := fun ρ : ℝ =>  (∫ x,(ψ x*W (probabilityVacancy d μ (ρ^2)) x)*
    B (curvature (probabilityVacancy d μ (ρ^2)) x))/ell ρ
  (∀ δ : ℝ,0 < δ → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),N ρ ≤ δ) ∧
    limsup (fun ρ : ℝ =>  (N ρ : EReal)) (𝓝[>] (0 : ℝ)) ≤ 0 := by
  letI : NeZero d := ⟨by omega⟩
  letI : Nonempty (Fin S.card) := S.alphabet_nonempty
  let ν := S.canonicalSymbolic hg hd hcap
  letI : IsProbabilityMeasure ν := S.canonicalSymbolic_probability hg hd hcap
  have hcapN : HarmonicMeasure.Potential.newtonianCapacityOn d (S.ballNative hg).attractor ≠ 0 := by
    simpa only [IFS.ballNative_attractor, capacity_eq_native] using hcap
  have hE := S.canonicalSymbolic_energy hg hd hcap
  obtain ⟨p,hp,hp1,hLower⟩ := S.canonicalSymbolic_child_mass hg hd hcap
  have hExact : HarmonicMeasure.IsExactDimensional ((S.ballNative hg).codedMeasure ν) s := by
    rw [S.canonicalSymbolic_code hg hd hcap]
    exact (ExactDim_iff_native _ _).mp he
  have hGN : HarmonicMeasure.Relaxation.IsWeight G :=
    (FixedScalarDefinitions.isWeight_iff G).mp hG
  have hLN : ∀ h t,HarmonicMeasure.Relaxation.EndpointAdmissible (d-1) h t →
      B h ≤ HarmonicMeasure.Relaxation.endpoint (d-1) G h t := by
    simpa only [FixedScalarDefinitions.admissible_eq, FixedScalarDefinitions.endpoint_eq]
      using hlower
  have hCW (ε : ℝ) : cutoffWeight G ε = HarmonicMeasure.Relaxation.cutoffWeight G ε :=
    funext fun z => FixedScalarDefinitions.cutoffWeight_eq G ε z
  have hCN : ∃ ε0 : ℝ,0 < ε0 ∧ ∀ ε : ℝ,0 < ε → ε < ε0 → ∀ h t,
      HarmonicMeasure.Relaxation.EndpointAdmissible (d-1) h t →
      -C*(1+|h|) ≤ HarmonicMeasure.Relaxation.endpoint (d-1)
        (HarmonicMeasure.Relaxation.cutoffWeight G ε) h t := by
    simpa only [FixedScalarDefinitions.admissible_eq, FixedScalarDefinitions.endpoint_eq, hCW]
      using hcutoff
  have hn := HarmonicMeasure.Annular.actual_root_borel_minorant_numerator_upper_large_cutoff
    d (S.ballNative hg) hd (S.ballNative_homotheties hg)
    (S.ballNative_contains_ball_two hg) (S.ballNative_half hg) (S.ballNative_into_two hg)
    ν hcapN hE p hp hp1 hLower hExact hs ψ hψ.1 hψ.2.1 hψ.2.2 hone
    hGN hB C hC hlinear hLN hCN
  dsimp only
  have hN : ∀ δ : ℝ,0 < δ → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      (∫ x,(ψ x*W (probabilityVacancy d (mu d hd S.K S.compact hcap) (ρ^2)) x)*
        B (curvature (probabilityVacancy d (mu d hd S.K S.compact hcap) (ρ^2)) x))/ell ρ ≤ δ := by
    intro δ hδ
    have hb := hn δ hδ
    dsimp only [ν] at hb
    simpa only [←S.probabilityVacancy_eq_native_root hg hd hcap,
      ←W_eq_native, ←curvature_eq_native, ell, HarmonicMeasure.Heat.logScale] using hb
  exact ⟨hN, ereal_limsup_le_zero_of_eventual_upper _ hN⟩

end PalomarHarmonic.Proofs
