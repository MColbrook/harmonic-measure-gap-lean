module

public import HarmonicMeasure.TailMinima
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section


/-! The number of actual tail-minimizing levels is forced by the total gain
of the tail infimum and an actual uniform increment bound. This proves the
deterministic counting step used in the capacity-rich-scale argument. -/
noncomputable section
open Filter Set Function
open scoped Topology
namespace HarmonicMeasure.Approximation

def regularIndices (b : ℕ → ℝ) (n M : ℕ) : Finset ℕ :=
  (Finset.Ico n M).filter (fun j => tailMinimum b j=b j)

 theorem tailMinimum_gain_le_regular_count (b : ℕ → ℝ) (hb : Tendsto b atTop atTop)
    (n M : ℕ) (hnM : n≤M) (B : ℝ)
    (hB : ∀ j∈Finset.Ico n M,b (j+1)-b j≤B) :
    tailMinimum b M-tailMinimum b n≤((regularIndices b n M).card : ℝ)*B := by
  have hinc (j : ℕ) (hj : j∈Finset.Ico n M) :
      tailMinimum b (j+1)-tailMinimum b j≤ if tailMinimum b j=b j then B else 0 := by
    by_cases hreg : tailMinimum b j=b j
    · rw [ite_eq_left hreg]
      exact (tailMinimum_increment_le b hb j hreg).trans (hB j hj)
    · rw [ite_eq_right hreg]
      have hn : ¬tailMinimum b j<tailMinimum b (j+1) :=
        fun h => hreg (tailMinimum_regular_of_increase b hb j h)
      have heq : tailMinimum b (j+1)=tailMinimum b j :=
        le_antisymm (le_of_not_gt hn) (tailMinimum_monotone b hb (Nat.le_succ j))
      rw [heq,sub_self]
  calc
    _ = ∑ j∈Finset.Ico n M,(tailMinimum b (j+1)-tailMinimum b j) :=
      (Finset.sum_Ico_sub (tailMinimum b) hnM).symm
    _ ≤ ∑ j∈Finset.Ico n M,if tailMinimum b j=b j then B else 0 := Finset.sum_le_sum hinc
    _ = _ := by rw [←Finset.sum_filter];simp [regularIndices]

 theorem lt_regular_count_of_tailMinimum_gain (b : ℕ → ℝ) (hb : Tendsto b atTop atTop)
    (n M : ℕ) (hnM : n≤M) (A B : ℝ) (hBpos : 0<B)
    (hB : ∀ j∈Finset.Ico n M,b (j+1)-b j≤B)
    (hgain : A<tailMinimum b M-tailMinimum b n) :
    A/B<((regularIndices b n M).card : ℝ) := by
  apply (div_lt_iff₀ hBpos).mpr
  exact hgain.trans_le (tailMinimum_gain_le_regular_count b hb n M hnM B hB)

end HarmonicMeasure.Approximation
