module

public import HarmonicMeasure.PhysicalNearestAssignment
public import HarmonicMeasure.SeparatedNets
public import HarmonicMeasure.FiniteNearestAssignment

@[expose] public section


/-! Genuine single-scale nearest assignment of the WHOLE compact source set.
This does not use coarseAvailable with an empty fine set: real infDist to the
empty set is zero. Existing Mathlib packing nets and the attributed project
nearest-cell proofs provide actual finite centres and Borel partition cells. -/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Metric
open scoped NNReal ENNReal Classical
namespace HarmonicMeasure.Approximation
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

theorem exists_full_set_uniform_mesh_assignment (E : Set X) (hE : IsCompact E)
    (k : NNReal) (hk : k ≠ 0) :
    ∃ Q : FiniteMeshAssignment E E k, ∀ i, Q.mesh i = k := by
  obtain ⟨N,z,_hinj,hmem,hsep,hcover⟩ :=
    exists_indexed_separated_net E E hE.totallyBounded (Subset.rfl) k hk
  refine ⟨⟨N,z,fun _ => k,finiteNearestCell E z,hmem,fun _ => hk,
    fun _ => le_rfl,?_,?_,?_,?_,?_⟩,fun _ => rfl⟩
  · intro i j hij
    simpa only [max_self] using hsep i j hij
  · intro i
    exact measurableSet_finiteNearestCell E hE.isClosed.measurableSet z i
  · exact finiteNearestCell_disjoint E z
  · exact iUnion_finiteNearestCell E z (k : ℝ) hcover
  · intro i
    exact finiteNearestCell_subset_ball E z (k : ℝ) hcover i

def fullSetUniformMeshAssignment (E : Set X) (hE : IsCompact E)
    (k : NNReal) (hk : k ≠ 0) : FiniteMeshAssignment E E k :=
  Classical.choose (exists_full_set_uniform_mesh_assignment E hE k hk)

theorem fullSetUniformMeshAssignment_mesh (E : Set X) (hE : IsCompact E)
    (k : NNReal) (hk : k ≠ 0) (i : Fin (fullSetUniformMeshAssignment E hE k hk).card) :
    (fullSetUniformMeshAssignment E hE k hk).mesh i = k :=
  Classical.choose_spec (exists_full_set_uniform_mesh_assignment E hE k hk) i

theorem fullSetUniformMeshAssignment_nonempty (E : Set X) (hE : IsCompact E)
    (hEn : E.Nonempty) (k : NNReal) (hk : k ≠ 0) :
    0 < (fullSetUniformMeshAssignment E hE k hk).card := by
  let Q := fullSetUniformMeshAssignment E hE k hk
  obtain ⟨x,hx⟩ := hEn
  have hxunion : x ∈ ⋃ i, Q.cell i := by rw [Q.union_cell]; exact hx
  obtain ⟨i,_⟩ := mem_iUnion.mp hxunion
  exact Nat.zero_lt_of_lt i.isLt

end HarmonicMeasure.Approximation
