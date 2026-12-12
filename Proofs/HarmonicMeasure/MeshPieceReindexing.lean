module

public import HarmonicMeasure.FiniteMeshAttractors
public import HarmonicMeasure.PhysicalIndexIdentity

@[expose] public section


/-! Physical centre/mesh reindexing preserves the actual affine maps and
all first-generation pieces. The target in every piece is the actual
attractor of the constructed system. -/
noncomputable section
open Set Filter Function MeasureTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation.FiniteMeshAssignment
variable {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [Nontrivial X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
variable {E D : Set X} {k : NNReal} (Q : FiniteMeshAssignment E D k)
    (hk : k ≤ 1) (hz : ∀ x∈E,‖x‖ ≤ (1/4 : ℝ))
    (L : NNReal) (hL : (4 : NNReal) ≤ L)
    (e : Fin Q.card ≃ I) (z : I → X) (m : I → NNReal) (hm : ∀ a,m a≠0)
    (hCentre : ∀ a,Q.centre a=z (e a)) (hMesh : ∀ a,Q.mesh a=m (e a))
include hCentre hMesh

theorem maps_eq_reindexed_affine (a : Fin Q.card) :
    (Q.system hk hz L hL).maps a=affineDilation (z (e a)) (m (e a)/L)
      (div_ne_zero (hm (e a)) (ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : NNReal) < 4) hL))) := by
  ext u
  change Q.centre a+(Q.mesh a/L : NNReal) • u=z (e a)+(m (e a)/L : NNReal) • u
  rw [hCentre,hMesh]

theorem reindexed_piece_subset_attractor (a : I) :
    affineDilation (z a) (m a/L)
      (div_ne_zero (hm a) (ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : NNReal) < 4) hL))) ''
      (Q.system hk hz L hL).attractor⊆(Q.system hk hz L hL).attractor := by
  let S := Q.system hk hz L hL
  intro x hx
  rw [S.attractor_invariant]
  apply mem_iUnion.mpr
  refine ⟨e.symm a,?_⟩
  have heq := Q.maps_eq_reindexed_affine hk hz L hL e z m hm hCentre hMesh (e.symm a)
  simpa only [S,heq,Equiv.apply_symm_apply] using hx

theorem union_reindexed_pieces_eq_attractor :
    (⋃ a : I,affineDilation (z a) (m a/L)
      (div_ne_zero (hm a) (ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : NNReal) < 4) hL))) ''
        (Q.system hk hz L hL).attractor)=(Q.system hk hz L hL).attractor := by
  let S := Q.system hk hz L hL
  apply subset_antisymm
  · intro x hx
    obtain ⟨a,ha⟩ := mem_iUnion.mp hx
    exact Q.reindexed_piece_subset_attractor hk hz L hL e z m hm hCentre hMesh a ha
  · intro x hx
    rw [S.attractor_invariant] at hx
    obtain ⟨a,ha⟩ := mem_iUnion.mp hx
    apply mem_iUnion.mpr
    refine ⟨e a,?_⟩
    rw [Q.maps_eq_reindexed_affine hk hz L hL e z m hm hCentre hMesh a] at ha
    exact ha

end HarmonicMeasure.Approximation.FiniteMeshAssignment
