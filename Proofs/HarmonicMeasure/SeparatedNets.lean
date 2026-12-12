module

public import Mathlib.Topology.MetricSpace.CoveringNumbers

@[expose] public section


/-! Actual finite maximal separated nets for the centre construction in the
self-similar approximation. Reuses Mathlib's packing/covering-number theory
(Yael Dillies and its source contributors); the selected net is a genuine
subset of the available set, even when that set is not closed. -/
noncomputable section
open Set Function Metric
open scoped ENNReal NNReal
namespace HarmonicMeasure.Approximation
variable {X : Type*} [MetricSpace X]

 theorem packingNumber_ne_top_of_totallyBounded (A : Set X)
    (hA : TotallyBounded A) (r : NNReal) (hr : r ≠ 0) :
    Metric.packingNumber r A ≠ ⊤ := by
  obtain ⟨C,hCA,hC,hcover⟩ :=
    Metric.exists_finite_isCover_of_totallyBounded
      (ε := r/2) (div_ne_zero hr (by norm_num)) hA
  have hb : Metric.packingNumber r A ≤ C.encard := calc
    Metric.packingNumber r A = Metric.packingNumber (2*(r/2)) A := by
      congr 1
      ring
    _ ≤ Metric.externalCoveringNumber (r/2) A :=
      Metric.packingNumber_two_mul_le_externalCoveringNumber (r/2) A
    _ ≤ C.encard := hcover.externalCoveringNumber_le_encard
  exact ne_of_lt (hb.trans_lt hC.encard_lt_top)

/-- The selected set really is finite, separated and covers the entire
available subset. No closedness of the available subset is required. -/
theorem exists_finite_separated_net (E A : Set X) (hE : TotallyBounded E)
    (hAE : A ⊆ E) (r : NNReal) (hr : r ≠ 0) :
    ∃ C : Set X,C ⊆ A ∧ C.Finite ∧
      C.Pairwise (fun x y => (r : ℝ)<dist x y) ∧
      ∀ x∈A,∃ z∈C,dist x z≤r := by
  have hp := packingNumber_ne_top_of_totallyBounded A (hE.subset hAE) r hr
  let C := Metric.maximalSeparatedSet r A
  have hCA : C ⊆ A := Metric.maximalSeparatedSet_subset
  have hC : C.Finite := Set.encard_ne_top_iff.mp (by
    rw [show C.encard=Metric.packingNumber r A from Metric.encard_maximalSeparatedSet hp]
    exact hp)
  have hsep : Metric.IsSeparated r C := Metric.isSeparated_maximalSeparatedSet
  have hcover : Metric.IsCover r A C := Metric.isCover_maximalSeparatedSet hp
  refine ⟨C,hCA,hC,?_,?_⟩
  · intro x hx y hy hxy
    have hh := hsep hx hy hxy
    change (r : ℝ≥0∞)<edist x y at hh
    rw [edist_nndist,ENNReal.coe_lt_coe] at hh
    exact_mod_cast hh
  · intro x hx
    obtain ⟨z,hz,hxz⟩ := hcover hx
    exact ⟨z,hz,by exact_mod_cast hxz⟩

/-- Indexing the actual net introduces neither repeated centres nor a
nonempty-set premise. An empty available set produces zero centres. -/
theorem exists_indexed_separated_net (E A : Set X) (hE : TotallyBounded E)
    (hAE : A ⊆ E) (r : NNReal) (hr : r ≠ 0) :
    ∃ (N : ℕ) (z : Fin N → X),Injective z ∧
      (∀ i,z i∈A) ∧
      (∀ i j,i≠j → (r : ℝ)<dist (z i) (z j)) ∧
      ∀ x∈A,∃ i,dist x (z i)≤r := by
  obtain ⟨C,hCA,hC,hsep,hcover⟩ := exists_finite_separated_net E A hE hAE r hr
  let : Fintype C := hC.fintype
  let e := Fintype.equivFin C
  refine ⟨Fintype.card C,fun i => (e.symm i).1,?_,?_,?_,?_⟩
  · exact Subtype.val_injective.comp e.symm.injective
  · intro i
    exact hCA (e.symm i).2
  · intro i j hij
    apply hsep (e.symm i).2 (e.symm j).2
    intro h
    apply hij
    exact e.symm.injective (Subtype.ext h)
  · intro x hx
    obtain ⟨z,hz,hxz⟩ := hcover x hx
    exact ⟨e ⟨z,hz⟩,by simpa only [Equiv.symm_apply_apply] using hxz⟩

end HarmonicMeasure.Approximation
