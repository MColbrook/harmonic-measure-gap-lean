module

public import WeightedGoodRegionBudget

@[expose] public section


/-! Actual good-region contact trimming: every set is the genuine finite annular
union, and every contact radius, Hessian ratio and normalized loss is derived.
The zero/negative scales are assigned the empty set only outside the positive
scale filter; no smoothness or source data at zero are asserted. -/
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

theorem actual_annular_contact_trimming (hd : 3≤d)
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
    (ψ : Euclidean d → ℝ) (hψ : Measurable ψ)
    (hψBounds : ∀ x,0≤ψ x ∧ ψ x≤1) (hcψ : HasCompactSupport ψ) :
    ∀ η : ℝ,0<η → ∃ L x0 : ℝ,∃ A : ℝ → Set (Euclidean d),
      0≤L ∧ 0<x0 ∧ x0≤2 ∧ (∀ρ,MeasurableSet (A ρ)) ∧
      (∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),∀x∈A ρ,
        let v := normalizedHeatVacancy d S ν [] (ρ^2)
        gradient v x≠0 ∧ ‖rawHessian v x‖/energyWeight v x≤L ∧
          ∃r∈contactRadii d v x,r≤1 ∧ x0≤r*‖gradient v x‖/v x) ∧
      ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
        (∫x in (A ρ)ᶜ,ψ x*(energyWeight (normalizedHeatVacancy d S ν [] (ρ^2)) x+
          ‖rawHessian (normalizedHeatVacancy d S ν [] (ρ^2)) x‖))/Heat.logScale ρ≤η := by
  classical
  intro η hη
  obtain ⟨β,hβ,hBad⟩ := actual_compact_supported_good_compl_energy_small d S hd hHom hB hHalf
    hInto ν hcap hE p hp hp1 hlower ψ hψ hψBounds hcψ η hη
  obtain ⟨L,x0,hL,hx0,hx02,hContact⟩ := actual_annular_good_region_contact_bounds d S hd hHom hB hHalf
    hInto ν hcap hE p hp hp1 hlower β hβ
  let A : ℝ → Set (Euclidean d) := fun ρ => if hρ : 0<ρ then actualAnnularGoodRegion d S ν ρ hρ β else ∅
  refine ⟨L,x0,A,hL,hx0,hx02,?_,?_,?_⟩
  · intro ρ
    by_cases hρ : 0<ρ
    · simpa only [A,dif_pos hρ] using (hContact ρ hρ).1
    · simp only [A,dif_neg hρ,MeasurableSet.empty]
  · filter_upwards [self_mem_nhdsWithin] with ρ hρ
    change 0<ρ at hρ
    intro x hx
    have hxA : x∈actualAnnularGoodRegion d S ν ρ hρ β := by simpa only [A,dif_pos hρ] using hx
    have hh := (hContact ρ hρ).2 x hxA
    exact ⟨hh.1,hh.2.2.1,hh.2.2.2⟩
  · filter_upwards [hBad,self_mem_nhdsWithin] with ρ hBρ hρ
    change 0<ρ at hρ
    simpa only [A,dif_pos hρ] using (hBρ hρ).2

end HarmonicMeasure.Annular
