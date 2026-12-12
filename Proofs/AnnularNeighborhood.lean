module

public import AnnularCoreGeometry
public import CompactSeparatedNeighborhood
public import AnnularLocalC3

@[expose] public section


/-! Actual separated annular neighborhood and word-uniform C3 bounds on
the manuscript's literal closure Abar. Positive distance and derivative
control are derived, rather than imposed as desired family constraints. -/
noncomputable section
open Filter Set MeasureTheory Metric
open HarmonicMeasure.SelfSimilar
open scoped ENNReal NNReal Topology ContDiff Laplacian
namespace HarmonicMeasure.Annular
open Potential
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]
variable (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))

theorem actual_annular_separated_neighborhood
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2)) :
    ∃ δ : ℝ,0<δ ∧ ∃ U : Set (Euclidean d),IsOpen U ∧ annularCore d S⊆U ∧
      U⊆ball (0 : Euclidean d) (11/8) ∧ ∀ x∈U,∀ y∈S.attractor,2*δ≤‖x-y‖ := by
  obtain ⟨hA,hAC,_hAB⟩ := annularCore_compact_subset d S hHom
  exact compact_core_separated_neighborhood (annularCore d S) S.attractor hA S.attractor_compact
    (annularCore_disjoint_attractor d S hHom hHalf) _hAB

theorem actual_annular_vacancy_uniform_C3 (hd : 3≤d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹) :
    ∃ C : ℝ,0<C ∧ ∀ w : List I,ν (symbolicCylinder w)≠0 →
      ∀ x∈annularCore d S,∀ n : ℕ,n≤3 →
        ‖iteratedFDeriv ℝ n (normalizedCylinderVacancy d S ν w) x‖≤C := by
  obtain ⟨δ,hδ,U,hU,hAU,hUB,hsep⟩ := actual_annular_separated_neighborhood d S hHom hHalf
  obtain ⟨hA,_hAC,hAB⟩ := annularCore_compact_subset d S hHom
  apply actual_Uw_uniform_local_C3_bound d S hd hHom hB hHalf ν hcap hE δ hδ
    (annularCore d S) U hA hU hAU _ hsep
  exact hAB.trans (closedBall_subset_closedBall (by norm_num))

end HarmonicMeasure.Annular
