module

public import HarmonicMeasure.NestedBallBuffers
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

@[expose] public section


/-! Trimming the actual open buffer annuli preserves mass quantitatively.
The least-cover classes of retained points lie outside every earlier outer set. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
variable {X : Type*} [MeasurableSpace X]

def bufferTrim (J : ℕ) (F : Set X) (U W : Fin J → Set X) : Set X :=
  (F ∩ ⋃ i,U i) \ ⋃ i,W i\U i

 theorem measurableSet_bufferTrim (J : ℕ) (F : Set X) (hF : MeasurableSet F)
    (U W : Fin J → Set X) (hU : ∀ i,MeasurableSet (U i))
    (hW : ∀ i,MeasurableSet (W i)) : MeasurableSet (bufferTrim J F U W) :=
  (hF.inter (MeasurableSet.iUnion hU)).diff (MeasurableSet.iUnion (fun i => (hW i).diff (hU i)))

 theorem measure_bufferTrim_compl_le (μ : Measure X) (J : ℕ) (F G : Set X)
    (U W : Fin J → Set X) (hcover : G⊆⋃ i,U i) :
    μ (F\bufferTrim J F U W)≤μ (F\G)+∑ i,μ (W i\U i) := by
  have hsub : F\bufferTrim J F U W⊆(F\G)∪⋃ i,W i\U i := by
    intro x hx
    by_cases hG : x∈G
    · right
      by_contra hb
      exact hx.2 ⟨⟨hx.1,hcover hG⟩,hb⟩
    · exact Or.inl ⟨hx.1,hG⟩
  calc
    μ (F\bufferTrim J F U W)≤μ ((F\G)∪⋃ i,W i\U i) := measure_mono hsub
    _≤μ (F\G)+μ (⋃ i,W i\U i) := measure_union_le _ _
    _≤μ (F\G)+∑ i,μ (W i\U i) := add_le_add le_rfl
      (by simpa only [tsum_fintype] using (measure_iUnion_le (μ := μ) (fun i => W i\U i)))

def leastCoverClass (J : ℕ) (F : Set X) (U : Fin J → Set X) (i : Fin J) : Set X :=
  (F ∩ U i) \ ⋃ j : {j : Fin J // j < i},U j.val

 theorem measurableSet_leastCoverClass (J : ℕ) (F : Set X) (hF : MeasurableSet F)
    (U : Fin J → Set X) (hU : ∀ i,MeasurableSet (U i)) (i : Fin J) :
    MeasurableSet (leastCoverClass J F U i) :=
  (hF.inter (hU i)).diff (MeasurableSet.iUnion (fun j => hU j.val))

 theorem leastCoverClass_union (J : ℕ) (F : Set X) (U : Fin J → Set X)
    (hcover : F⊆⋃ i,U i) : (⋃ i,leastCoverClass J F U i)=F := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact hi.1.1
  · intro hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp (hcover hx)
    let S : Finset (Fin J) := Finset.univ.filter (fun i => x∈U i)
    have hS : S.Nonempty := ⟨k,by simp [S,hk]⟩
    let i := S.min' hS
    have hi : i∈S := Finset.min'_mem S hS
    have hUi : x∈U i := (Finset.mem_filter.mp hi).2
    apply mem_iUnion.mpr
    refine ⟨i,⟨hx,hUi⟩,?_⟩
    intro hbad
    obtain ⟨j,hj⟩ := mem_iUnion.mp hbad
    have hjS : j.val∈S := by simp [S,hj]
    have hmin : i≤j.val := Finset.min'_le S j.val hjS
    exact (not_le_of_gt j.property) hmin

 theorem leastCoverClass_pairwise (J : ℕ) (F : Set X) (U : Fin J → Set X) :
    Pairwise (Disjoint on (leastCoverClass J F U)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact hj.2 (mem_iUnion.mpr ⟨⟨i,h⟩,hi.1.2⟩)
  · exact hi.2 (mem_iUnion.mpr ⟨⟨j,h⟩,hj.1.2⟩)

 theorem leastCoverClass_outside_earlier_outer (J : ℕ) (F : Set X)
    (U W : Fin J → Set X) (i j : Fin J) (hji : j < i) (x : X)
    (hx : x∈leastCoverClass J (bufferTrim J F U W) U i) : x∉W j := by
  intro hW
  have hnU : x∉U j := fun hj => hx.2 (mem_iUnion.mpr ⟨⟨j,hji⟩,hj⟩)
  exact hx.1.1.2 (mem_iUnion.mpr ⟨j,hW,hnU⟩)

end HarmonicMeasure.Approximation
