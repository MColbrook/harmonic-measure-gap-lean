module

public import CanonicalPrefixPositive
public import HarmonicMeasure.SelfSimilarMeasureCoding

@[expose] public section


/-! Actual supported energy-minimizing coded laws equal the literal canonical
equilibrium probability by the proved uniqueness theorem. The following
wrappers discharge canonical-law identification before applying coarse
comparison and child-mass results to the manuscript's actual coded law. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Metric
open HarmonicMeasure.Potential HarmonicMeasure.SelfSimilar HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Potential

theorem supported_minimizing_probability_eq_canonical (d : ℕ) (hd : 3≤d)
    (K : Set (Euclidean d)) (hK : IsCompact K) (hcap : newtonianCapacityOn d K≠0)
    (π : ProbabilityMeasure (Euclidean d)) (hs : (π : Measure (Euclidean d)) Kᶜ=0)
    (hI : newtonianEnergy d (π : Measure (Euclidean d))=(newtonianCapacityOn d K)⁻¹) :
    π=canonicalEquilibriumProbability d hd K hK hcap := by
  obtain ⟨ρ,hρ,hUnique⟩ := existsUnique_newtonian_equilibrium_probability d hd K hK hcap
  exact (hUnique π ⟨hs,hI⟩).trans (hUnique (canonicalEquilibriumProbability d hd K hK hcap)
    ⟨canonicalEquilibriumProbability_carried d hd K hK hcap,
      canonicalEquilibriumProbability_energy d hd K hK hcap⟩).symm

variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]

theorem coded_minimizing_probability_eq_canonical (d : ℕ) [NeZero d] (hd : 3≤d)
    (S : SimilaritySystem I (Euclidean d)) (hcap : newtonianCapacityOn d S.attractor≠0)
    (ν : Measure (ℕ→I)) [IsProbabilityMeasure ν]
    (hI : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹) :
    S.codedMeasure ν=(canonicalEquilibriumProbability d hd S.attractor S.attractor_compact hcap : Measure (Euclidean d)) := by
  let π : ProbabilityMeasure (Euclidean d) := ⟨S.codedMeasure ν,S.codedMeasure_isProbability ν⟩
  exact congrArg (fun ρ : ProbabilityMeasure (Euclidean d)=>(ρ : Measure (Euclidean d)))
    (supported_minimizing_probability_eq_canonical d hd S.attractor S.attractor_compact hcap π
      (S.codedMeasure_carried_by_attractor ν) hI)

end HarmonicMeasure.Potential
namespace HarmonicMeasure.Heat
variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]

theorem coded_minimizer_coarse_prefix_comparison (d : ℕ) [NeZero d] (hd : 3≤d)
    (S : SimilaritySystem I (Ambient d))
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Ambient d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Ambient d) (1/2))
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (ν : Measure (ℕ→I)) [IsProbabilityMeasure ν]
    (hI : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹) :
    ∃ Q : ℝ,1≤Q ∧ S.SpatialPrefixComparison (S.codedMeasure ν) Q⁻¹ Q := by
  rw [coded_minimizing_probability_eq_canonical d hd S hcap ν hI]
  exact exists_canonical_coarse_spatial_prefix_comparison d hd S hHom hB hHalf hcap

theorem coded_minimizer_uniform_child_mass_lower_bound (d : ℕ) [NeZero d] (hd : 3≤d)
    (S : SimilaritySystem I (Ambient d))
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Ambient d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Ambient d) (1/2))
    (hInto : ∀ i,MapsTo (S.maps i) (closedBall (0 : Ambient d) 1) (closedBall 0 1))
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (ν : Measure (ℕ→I)) [IsProbabilityMeasure ν]
    (hI : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹) :
    ∃ pstar : ℝ,0<pstar ∧ pstar≤1 ∧ ∀ (i : I) (w : List I),
      pstar*(S.codedMeasure ν).real (S.attractorCylinder w)≤
        (S.codedMeasure ν).real (S.attractorCylinder (i::w)) := by
  rw [coded_minimizing_probability_eq_canonical d hd S hcap ν hI]
  exact canonical_uniform_child_mass_lower_bound d hd S hHom hB hHalf hInto hcap

end HarmonicMeasure.Heat
