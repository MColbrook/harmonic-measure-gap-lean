module

public import CodedHeatDimension
public import CodedCanonicalPrefix
public import CanonicalSelfSimilarDimension

@[expose] public section


/-!
Heat asymptotics for exact-dimensional equilibrium measures (Lemma 4.2). Dividing the capacitary heat vacancy by the capacity gives the heat regularisation of the equilibrium energy minus the potential of the probability measure.
-/
noncomputable section
open Filter Set MeasureTheory Metric
open HarmonicMeasure.SelfSimilar HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace
namespace HarmonicMeasure.Heat
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096
variable {I : Type*} [Fintype I] [Nonempty I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]
variable (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))

theorem canonical_paper_heat_dimension (hd : 3 ≤ d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Euclidean d) 2 ⊆ S.carrier)
    (hHalf : S.attractor ⊆ closedBall (0 : Euclidean d) (1/2))
    (hInto : ∀ i,S.maps i '' closedBall (0 : Euclidean d) 2 ⊆ ball (0 : Euclidean d) 1)
    (hcap : newtonianCapacityOn d S.attractor ≠ 0)
    {s : NNReal} (hExact : IsExactDimensional
      (canonicalEquilibriumProbability d hd S.attractor S.attractor_compact hcap : Measure (Euclidean d)) s)
    (hs : (d : ℝ)-1 < (s : ℝ))
    (ψ : Euclidean d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hψn : ∀ x,0 ≤ ψ x) (hψle : ∀ x,ψ x ≤ 1)
    (hψone : ∀ y∈S.attractor,∀ᶠ x in 𝓝 y,ψ x=1) :
    let e := canonicalCapacitaryMeasure d hd S.attractor S.attractor_compact
    let v := fun t x => (newtonianCapacityOn d S.attractor).toReal⁻¹ * vacancy d e t x
    Tendsto (fun ρ : ℝ => (∫ x,ψ x*energyWeight (v (ρ^2)) x)/logScale ρ)
      (𝓝[>] (0 : ℝ)) (𝓝 ((s : ℝ)-(d : ℝ)+2)) ∧
    (∀ ε : ℝ,0 < ε → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      (s : ℝ)-(d : ℝ)+1-ε ≤
        (∫ x,ψ x*normalSecond (rawHessian (v (ρ^2)) x) (gradient (v (ρ^2)) x))/logScale ρ) := by
  dsimp only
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
  obtain ⟨p,hp,hp1,hLower⟩ := coded_minimizer_uniform_child_mass_lower_bound d hd S hHom
    hB hHalf hInto1 hcap ν hI
  have hExactν : IsExactDimensional (S.codedMeasure ν) s := by rw [hCode];exact hExact
  have hResult := coded_heat_dimension d S hd ν hcap hI hHalf p hp hp1 hLower hExactν hs
    ψ hψ hcψ hψn hψle hψone
  have hFun (ρ : ℝ) (hρ : 0 < ρ) :
      Annular.normalizedHeatVacancy d S ν [] (ρ^2)=
        fun x => (newtonianCapacityOn d S.attractor).toReal⁻¹ *
          vacancy d (canonicalCapacitaryMeasure d hd S.attractor S.attractor_compact) (ρ^2) x :=
    funext fun x => (coded_root_heat_eq_canonical_normalization d S hd ν hcap hI (sq_pos_of_pos hρ) x).2
  constructor
  · apply hResult.1.congr'
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    change 0 < ρ at hρ
    rw [hFun ρ hρ]
  · intro ε hε
    filter_upwards [hResult.2 ε hε,self_mem_nhdsWithin] with ρ hr hρ
    change 0 < ρ at hρ
    rwa [hFun ρ hρ] at hr

end HarmonicMeasure.Heat
