module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

@[expose] public section


/-! Borel first qualifying classes for actual finite measurable real tests.
Reuses Mathlib measurable_find, retaining least-index rather than an arbitrary
nonmeasurable choice. The actual tests will be finite capacity-band sums. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
variable {X : Type*} [MeasurableSpace X]

 theorem exists_borel_first_threshold_classes (J : ℕ) (f : Fin J → X → ℝ)
    (hf : ∀ i,Measurable (f i)) (G : Set X) (hG : MeasurableSet G) (W : ℝ)
    (hcover : ∀ x∈G,∃ i : Fin J,W≤f i x) :
    ∃ F : Fin J → Set X,(∀ i,MeasurableSet (F i) ∧ F i⊆G) ∧
      Pairwise (Disjoint on F) ∧ (⋃ i,F i)=G ∧
        ∀ i x,x∈F i → W≤f i x ∧ ∀ k : Fin J,k < i → f k x<W := by
  let p : X → ℕ → Prop := fun x n =>
    (x∈G ∧ ∃ hn : n<J,W≤f ⟨n,hn⟩ x) ∨ (x∉G ∧ n=0)
  have hp (x : X) : ∃ n,p x n := by
    by_cases hx : x∈G
    · obtain ⟨i,hi⟩ := hcover x hx
      exact ⟨i.val,Or.inl ⟨hx,i.isLt,hi⟩⟩
    · exact ⟨0,Or.inr ⟨hx,rfl⟩⟩
  have hmp (n : ℕ) : MeasurableSet {x | p x n} := by
    have hL : MeasurableSet {x | x∈G ∧ ∃ hn : n<J,W≤f ⟨n,hn⟩ x} := by
      by_cases hn : n<J
      · have heq : {x | x∈G ∧ ∃ h : n<J,W≤f ⟨n,h⟩ x}=
            G∩{x | W≤f ⟨n,hn⟩ x} := by
          ext x
          constructor
          · rintro ⟨hx,h,hf⟩
            exact ⟨hx,hf⟩
          · rintro ⟨hx,hf⟩
            exact ⟨hx,hn,hf⟩
        rw [heq]
        exact hG.inter (measurableSet_le measurable_const (hf ⟨n,hn⟩))
      · have heq : {x | x∈G ∧ ∃ h : n<J,W≤f ⟨n,h⟩ x}=(∅ : Set X) := by
          ext x
          constructor
          · rintro ⟨_,h,_⟩
            exact False.elim (hn h)
          · intro h
            exact False.elim h
        rw [heq]
        exact MeasurableSet.empty
    have hR : MeasurableSet {x | x∉G ∧ n=0} := by
      by_cases hn : n=0
      · have heq : {x | x∉G ∧ n=0}=Gᶜ := by ext x;simp [hn]
        rw [heq]
        exact hG.compl
      · simpa only [hn,and_false,ofPred_false] using (MeasurableSet.empty : MeasurableSet (∅ : Set X))
    exact hL.union hR
  let b : X → ℕ := fun x => Nat.find (hp x)
  have hb : Measurable b := measurable_find hp hmp
  have hbound (x : X) (hx : x∈G) : ∃ hn : b x<J,W≤f ⟨b x,hn⟩ x := by
    have hh := Nat.find_spec (hp x)
    change p x (b x) at hh
    rcases hh with ⟨_,hn,hf⟩ | ⟨hn,_⟩
    · exact ⟨hn,hf⟩
    · exact False.elim (hn hx)
  let F : Fin J → Set X := fun i => G∩{x | b x=i.val}
  refine ⟨F,?_,?_,?_,?_⟩
  · intro i
    exact ⟨hG.inter (hb (measurableSet_singleton i.val)),inter_subset_left⟩
  · intro i k hik
    apply Set.disjoint_left.mpr
    intro x hi hk
    have hbi : b x=i.val := hi.2
    have hbk : b x=k.val := hk.2
    exact hik (Fin.ext (hbi.symm.trans hbk))
  · ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact hi.1
    · intro hx
      obtain ⟨hn,_⟩ := hbound x hx
      exact mem_iUnion.mpr ⟨⟨b x,hn⟩,⟨hx,rfl⟩⟩
  · intro i x hx
    have hbi : b x=i.val := hx.2
    obtain ⟨hn,hfi⟩ := hbound x hx.1
    have hei : (⟨b x,hn⟩ : Fin J)=i := Fin.ext hbi
    rw [hei] at hfi
    refine ⟨hfi,?_⟩
    intro k hki
    apply lt_of_not_ge
    intro hfk
    have hkb : k.val<b x := by rw [hbi];exact hki
    have hnot := Nat.find_min (hp x) hkb
    exact hnot (Or.inl ⟨hx.1,k.isLt,hfk⟩)

end HarmonicMeasure.Approximation
