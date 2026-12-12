module

public import HarmonicMeasure.CapacityBandSubsum
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fin.Rev

@[expose] public section


/-! Literal decreasing enumeration of the retained finite level set. Its
exact weighted sum is preserved, and level gaps give actual increasing
sphere radii with multiplier four. Empty level sets are retained honestly. -/
noncomputable section
open Set Filter Function Metric
open scoped ENNReal NNReal Topology BigOperators Classical
namespace HarmonicMeasure.Approximation

def descendingCapacityLevel (I : Finset ℕ) (i : Fin I.card) : ℕ :=
  I.orderEmbOfFin rfl (Fin.rev i)

theorem descendingCapacityLevel_mem (I : Finset ℕ) (i : Fin I.card) :
    descendingCapacityLevel I i∈I := I.orderEmbOfFin_mem rfl (Fin.rev i)

theorem descendingCapacityLevel_strictAnti (I : Finset ℕ) :
    StrictAnti (descendingCapacityLevel I) := by
  intro i j hij
  apply (I.orderEmbOfFin rfl).strictMono
  exact Fin.rev_lt_rev.mpr hij

theorem sum_descendingCapacityLevel (I : Finset ℕ) (a : ℕ → ℝ) :
    (∑ i : Fin I.card,a (descendingCapacityLevel I i))=∑ j∈I,a j := by
  apply Finset.sum_bij (fun i _ => descendingCapacityLevel I i)
  · intro i hi
    exact descendingCapacityLevel_mem I i
  · intro i hi j hj heq
    apply Fin.rev_injective
    exact (I.orderEmbOfFin rfl).injective heq
  · intro j hj
    have hjRange : j∈Set.range (I.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hj
    obtain ⟨i,hi⟩ := hjRange
    refine ⟨Fin.rev i,Finset.mem_univ _,?_⟩
    simpa only [descendingCapacityLevel,Fin.rev_rev] using hi
  · intro i hi
    rfl

def selectedAnnularRadius (I : Finset ℕ) (i : Fin I.card) : ℝ :=
  8*dyadicRadius (descendingCapacityLevel I i)

theorem selectedAnnularRadius_pos (I : Finset ℕ) (i : Fin I.card) :
    0 < selectedAnnularRadius I i := mul_pos (by norm_num) (dyadicRadius_pos _)

theorem selectedAnnularRadius_gap (I : Finset ℕ)
    (hGap : ∀ i∈I,∀ j∈I,i < j → i+2 ≤ j) :
    ∀ i j : Fin I.card,i < j → 4*selectedAnnularRadius I i ≤ selectedAnnularRadius I j := by
  intro i j hij
  have hLevels := descendingCapacityLevel_strictAnti I hij
  have hIndex := hGap (descendingCapacityLevel I j) (descendingCapacityLevel_mem I j)
    (descendingCapacityLevel I i) (descendingCapacityLevel_mem I i) hLevels
  have h := dyadicRadius_antitone hIndex
  have heq : dyadicRadius (descendingCapacityLevel I j+2)=dyadicRadius (descendingCapacityLevel I j)/4 := by
    dsimp only [dyadicRadius]
    rw [pow_add]
    norm_num
    ring
  rw [heq] at h
  dsimp only [selectedAnnularRadius]
  nlinarith only [h]

theorem selectedAnnularRadius_bounds (I : Finset ℕ) (a b : ℕ)
    (hI : I⊆Finset.Icc a b) (i : Fin I.card) :
    8*dyadicRadius b ≤ selectedAnnularRadius I i ∧ selectedAnnularRadius I i ≤ 8*dyadicRadius a := by
  have hLevels := Finset.mem_Icc.mp (hI (descendingCapacityLevel_mem I i))
  exact ⟨mul_le_mul_of_nonneg_left (dyadicRadius_antitone hLevels.2) (by norm_num),
    mul_le_mul_of_nonneg_left (dyadicRadius_antitone hLevels.1) (by norm_num)⟩

end HarmonicMeasure.Approximation
