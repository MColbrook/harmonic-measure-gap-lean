module

public import WordAnnulusUniqueness
public import CanonicalSelfSimilarDimension
public import CodedCanonicalPrefix

@[expose] public section


/-!
The trimming estimates of Lemma 4.3 for the canonical equilibrium measure, with the open parent annulus and a tangent radius proportional to the contraction ratio of the word.
-/
noncomputable section
open Filter Set MeasureTheory Metric
open HarmonicMeasure.SelfSimilar HarmonicMeasure.Reduction HarmonicMeasure.Contact
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace
namespace HarmonicMeasure.Annular
open Potential
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096
variable {I : Type*} [Fintype I] [Nonempty I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]
variable (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))

theorem canonical_paper_trimming (hd : 3 ≤ d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Euclidean d) 2 ⊆ S.carrier)
    (hHalf : S.attractor ⊆ closedBall (0 : Euclidean d) (1/2))
    (hInto : ∀ i,S.maps i '' closedBall (0 : Euclidean d) 2 ⊆ ball (0 : Euclidean d) 1)
    (hcap : newtonianCapacityOn d S.attractor ≠ 0) :
    let μ : Measure (Euclidean d) := canonicalEquilibriumProbability d hd S.attractor S.attractor_compact hcap
    let ν : Measure (ℕ→I) := S.symbolicMeasure μ
    S.codedMeasure ν=μ ∧
    (∀ ψ : Euclidean d→ℝ,Measurable ψ → (∀ x,0 ≤ ψ x ∧ ψ x ≤ 1) → HasCompactSupport ψ →
      Tendsto (fun β : ℝ => limsup (fun ρ : ℝ => paperGoodComplEnergyRatio d S ν ψ β ρ)
        (𝓝[>] (0 : ℝ))) (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
    (∀ β : ℝ,0 < β → ∃ L κ c : ℝ,0 ≤ L ∧ 0 < κ ∧ κ ≤ 1 ∧ 0 < c ∧
      ∀ ρ : ℝ,∀ hρ : 0 < ρ,∀ w : List I,∀ x : Euclidean d,
        x∈paperAnnularGoodRegion d S ν ρ hρ β →
        x∈S.wordMap w '' parentAnnulus d S →
        let v := normalizedHeatVacancy d S ν [] (ρ^2)
        ‖rawHessian v x‖≤L*energyWeight v x ∧
        ‖rawHessian v x‖/energyWeight v x≤L ∧
        c≤(S.wordRatio w : ℝ)*‖gradient v x‖/v x ∧
        (S.wordRatio w : ℝ)*κ∈contactRadii d v x ∧
        (S.wordRatio w : ℝ)*κ≤1) := by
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
  obtain ⟨p,hp,hp1,hLower⟩ := Heat.coded_minimizer_uniform_child_mass_lower_bound d hd S hHom
    hB hHalf hInto1 hcap ν hI
  refine ⟨hCode,?_,?_⟩
  · intro ψ hψ hψBounds hcψ
    exact paper_good_compl_energy_iterated_limsup d S hd hHom hB hHalf hInto ν hcap hI
      p hp hp1 hLower ψ hψ hψBounds hcψ
  · intro β hβ
    exact paper_good_region_uniform_tangent_radius d S hd hHom hB hHalf hInto ν hcap hI
      p hp hp1 hLower β hβ

end HarmonicMeasure.Annular
