module

public import GeometricSelfSimilarBounds
public import HarmonicMeasure.AffineSystems

@[expose] public section


/-! A compact nonempty invariant set is the actual coding attractor. This
bridges an elementary finite-IFS statement to the checked coding construction.
The backwards itinerary is constructed, not assumed as extra symbolic data. -/
noncomputable section
open Set Function
namespace HarmonicMeasure.SelfSimilar.SimilaritySystem
variable {I X : Type*} [Fintype I] [MetricSpace X] [Nontrivial X] [CompleteSpace X]

theorem attractor_eq_carrier_of_cover (S : SimilaritySystem I X)
    (hCover : S.carrier ⊆ ⋃ i : I,S.maps i '' S.carrier) : S.attractor = S.carrier := by
  classical
  apply Set.Subset.antisymm
  · rintro y ⟨a,rfl⟩
    exact S.coding_mem_carrier a
  · intro x hx
    have hpre : ∀ z : S.carrier, ∃ p : I × S.carrier,S.maps p.1 p.2 = z := by
      intro z
      obtain ⟨i,y,hy,heq⟩ := Set.mem_iUnion.mp (hCover z.property)
      exact ⟨(i,⟨y,hy⟩),heq⟩
    let pre : S.carrier → I × S.carrier := fun z => Classical.choose (hpre z)
    have hp (z : S.carrier) : S.maps (pre z).1 (pre z).2 = z := Classical.choose_spec (hpre z)
    let state : ℕ → S.carrier := Nat.rec ⟨x,hx⟩ (fun _ z => (pre z).2)
    let a : ℕ → I := fun n => (pre (state n)).1
    have step (n : ℕ) : S.maps (a n) (state (n+1)).val = (state n).val := by
      change S.maps (pre (state n)).1 (pre (state n)).2.val = (state n).val
      exact hp (state n)
    have repr (n : ℕ) : S.wordMap (PiNat.res a n) (state n).val = x := by
      induction n with
      | zero => simp [PiNat.res_zero,wordMap,state]
      | succ n ih =>
        rw [PiNat.res_succ]
        change S.wordMap (PiNat.res a n) (S.maps (a n) (state (n+1)).val) = x
        rw [step n]
        exact ih
    have hcode : x = S.coding a := S.coding_unique a (fun n => ⟨(state n).val,(state n).property,repr n⟩)
    exact ⟨a,hcode.symm⟩

theorem attractor_eq_of_invariant_compact (S : SimilaritySystem I X)
    (K : Set X) (hK : IsCompact K) (hne : K.Nonempty) (hSub : K ⊆ S.carrier)
    (hInv : K = ⋃ i : I,S.maps i '' K) : S.attractor = K := by
  let T : SimilaritySystem I X := {
    maps := S.maps
    carrier := K
    compact := hK
    nonempty := hne
    into := fun i x hx => hInv ▸ Set.mem_iUnion.mpr ⟨i,x,hx,rfl⟩
    contracting := S.contracting
    separated := fun i j hij => (S.separated hij).mono (Set.image_mono hSub) (Set.image_mono hSub) }
  have hTS : T.attractor = S.attractor := attractor_eq_of_attractor_subset_carrier T S rfl (by
    rintro y ⟨a,rfl⟩
    exact hSub (T.coding_mem_carrier a))
  have hTK : T.attractor = K := T.attractor_eq_carrier_of_cover (by simpa only [T] using hInv.le)
  exact hTS.symm.trans hTK

end HarmonicMeasure.SelfSimilar.SimilaritySystem
