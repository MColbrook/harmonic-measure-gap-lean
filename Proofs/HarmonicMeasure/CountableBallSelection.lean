module

public import Mathlib.Topology.Bases
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Data.Nat.Find

@[expose] public section


/-! A genuine countable Borel partition subordinate to an arbitrary open
cover in a second-countable space. The least encoded covering index gives
the measurable countable choice used at a source hitting time. -/
noncomputable section
open Set Function
open scoped Classical
namespace HarmonicMeasure.Approximation
variable {X I : Type*} [MeasurableSpace X]

def encodedFirstCoverClass [Encodable I] (U : I → Set X) (i : I) : Set X :=
  U i\⋃ j : I,⋃ (_h : Encodable.encode j < Encodable.encode i),U j

theorem encodedFirstCoverClass_properties [Encodable I]
    (U : I → Set X) (hU : ∀ i,MeasurableSet (U i)) :
    (∀ i,MeasurableSet (encodedFirstCoverClass U i)) ∧
      Pairwise (Disjoint on (encodedFirstCoverClass U)) ∧
      (⋃ i,encodedFirstCoverClass U i)=(⋃ i,U i) ∧
      ∀ i,encodedFirstCoverClass U i⊆U i := by
  refine ⟨?_,?_,?_,fun i => diff_subset⟩
  · intro i
    exact (hU i).diff (MeasurableSet.iUnion (fun j =>
      MeasurableSet.iUnion (fun _h => hU j)))
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have henc : Encodable.encode i≠Encodable.encode j := fun h => hij (Encodable.encode_injective h)
    rcases lt_or_gt_of_ne henc with hlt | hgt
    · exact hxj.2 (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hlt,hxi.1⟩⟩)
    · exact hxi.2 (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hgt,hxj.1⟩⟩)
  · apply subset_antisymm
    · intro x hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨i,hi.1⟩
    · intro x hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      have hex : ∃ n : ℕ,∃ j : I,Encodable.encode j=n ∧ x∈U j :=
        ⟨Encodable.encode i,i,rfl,hi⟩
      obtain ⟨j,hj,hxj⟩ := Nat.find_spec hex
      refine mem_iUnion.mpr ⟨j,hxj,?_⟩
      intro hEarly
      obtain ⟨l,hl⟩ := mem_iUnion.mp hEarly
      obtain ⟨hlt,hxl⟩ := mem_iUnion.mp hl
      have hlt' : Encodable.encode l < Nat.find hex := by rwa [←hj]
      exact Nat.find_min hex hlt' ⟨l,rfl,hxl⟩

theorem exists_countable_open_subordinate_partition
    [TopologicalSpace X] [SecondCountableTopology X] [BorelSpace X]
    (U : I → Set X) (hU : ∀ i,IsOpen (U i)) :
    ∃ T : Set I,T.Countable ∧ ∃ A : T → Set X,
      (∀ i,MeasurableSet (A i)) ∧ Pairwise (Disjoint on A) ∧
      (⋃ i,A i)=(⋃ i,U i) ∧ ∀ i,A i⊆U i := by
  obtain ⟨T,hT,hUnion⟩ := TopologicalSpace.isOpen_iUnion_countable U hU
  letI : Countable T := hT.to_subtype
  letI : Encodable T := Encodable.ofCountable T
  have hProps := encodedFirstCoverClass_properties (fun i : T => U i)
    (fun i => (hU i).measurableSet)
  have hEq : (⋃ i : T,U i)=(⋃ i,U i) := by
    simpa only [iUnion_subtype] using hUnion
  exact ⟨T,hT,encodedFirstCoverClass (fun i : T => U i),
    hProps.1,hProps.2.1,hProps.2.2.1.trans hEq,hProps.2.2.2⟩

end HarmonicMeasure.Approximation
