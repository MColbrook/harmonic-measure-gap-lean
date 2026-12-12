module

public import Mathlib.Analysis.SpecialFunctions.Log.Monotone
public import Mathlib.Topology.Order.Basic
public import Mathlib.Order.Filter.IsBounded
public import Mathlib.Data.Finset.Max

@[expose] public section


/-! Actual tail infima of a coercive sequence, for the regular dyadic levels.
The infimum is proved attained; monotonicity and the condition for an increase
are conclusions. These statements do not assume the regular-level mechanism. -/
noncomputable section
open Filter Set Function
open scoped Topology
namespace HarmonicMeasure.Approximation

def tailMinimum (b : ℕ → ℝ) (j : ℕ) : ℝ := sInf (b '' Ici j)

 theorem exists_tail_minimizer (b : ℕ → ℝ) (hb : Tendsto b atTop atTop) (j : ℕ) :
    ∃ k,j≤k ∧ ∀ l,j≤l → b k≤b l := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hb.eventually (eventually_ge_atTop (b j+1)))
  let M := max N j
  have hj : j∈Finset.Icc j M := Finset.mem_Icc.mpr ⟨le_rfl,le_max_right _ _⟩
  obtain ⟨k,hk,hmin⟩ := Finset.exists_min_image (Finset.Icc j M) b ⟨j,hj⟩
  refine ⟨k,(Finset.mem_Icc.mp hk).1,?_⟩
  intro l hjl
  by_cases hl : l≤M
  · exact hmin l (Finset.mem_Icc.mpr ⟨hjl,hl⟩)
  · have hNl : N≤l := (le_max_left N j).trans (le_of_lt (lt_of_not_ge hl))
    exact (hmin j hj).trans ((le_add_of_nonneg_right zero_le_one).trans (hN l hNl))

 theorem tailMinimum_eq_of_minimizer (b : ℕ → ℝ) {j k : ℕ} (hjk : j≤k)
    (hmin : ∀ l,j≤l → b k≤b l) : tailMinimum b j=b k := by
  have hB : BddBelow (b '' Ici j) := ⟨b k,by rintro _ ⟨l,hl,rfl⟩;exact hmin l hl⟩
  apply le_antisymm
  · exact csInf_le hB ⟨k,hjk,rfl⟩
  · exact le_csInf ⟨b k,k,hjk,rfl⟩ (by rintro _ ⟨l,hl,rfl⟩;exact hmin l hl)

 theorem tailMinimum_attained (b : ℕ → ℝ) (hb : Tendsto b atTop atTop) (j : ℕ) :
    ∃ k,j≤k ∧ tailMinimum b j=b k := by
  obtain ⟨k,hjk,hmin⟩ := exists_tail_minimizer b hb j
  exact ⟨k,hjk,tailMinimum_eq_of_minimizer b hjk hmin⟩

 theorem tailMinimum_le (b : ℕ → ℝ) (hb : Tendsto b atTop atTop)
    {j k : ℕ} (hjk : j≤k) : tailMinimum b j≤b k := by
  obtain ⟨l,hjl,hmin⟩ := exists_tail_minimizer b hb j
  rw [tailMinimum_eq_of_minimizer b hjl hmin]
  exact hmin k hjk

 theorem tailMinimum_monotone (b : ℕ → ℝ) (hb : Tendsto b atTop atTop) :
    Monotone (tailMinimum b) := by
  intro j k hjk
  obtain ⟨l,hkl,heq⟩ := tailMinimum_attained b hb k
  rw [heq]
  exact tailMinimum_le b hb (hjk.trans hkl)

 theorem tailMinimum_recurrence (b : ℕ → ℝ) (hb : Tendsto b atTop atTop) (j : ℕ) :
    tailMinimum b j=min (b j) (tailMinimum b (j+1)) := by
  apply le_antisymm
  · exact le_min (tailMinimum_le b hb le_rfl) (tailMinimum_monotone b hb (Nat.le_succ j))
  · obtain ⟨k,hjk,heq⟩ := tailMinimum_attained b hb j
    rw [heq]
    by_cases hk : k=j
    · simpa only [hk] using min_le_left (b j) (tailMinimum b (j+1))
    · exact (min_le_right _ _).trans (tailMinimum_le b hb (by omega : j+1≤k))

 theorem tailMinimum_regular_of_increase (b : ℕ → ℝ) (hb : Tendsto b atTop atTop)
    (j : ℕ) (hincr : tailMinimum b j<tailMinimum b (j+1)) : tailMinimum b j=b j := by
  have heq := tailMinimum_recurrence b hb j
  by_cases h : b j≤tailMinimum b (j+1)
  · simpa only [min_eq_left h] using heq
  · rw [min_eq_right (le_of_not_ge h)] at heq
    exact False.elim (ne_of_lt hincr heq)

 theorem tailMinimum_increment_le (b : ℕ → ℝ) (hb : Tendsto b atTop atTop)
    (j : ℕ) (hreg : tailMinimum b j=b j) :
    tailMinimum b (j+1)-tailMinimum b j≤b (j+1)-b j := by
  rw [hreg]
  exact sub_le_sub_right (tailMinimum_le b hb le_rfl) _

 theorem tailMinimum_tendsto (b : ℕ → ℝ) (hb : Tendsto b atTop atTop) :
    Tendsto (tailMinimum b) atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hb.eventually (eventually_ge_atTop a))
  filter_upwards [eventually_ge_atTop N] with j hj
  obtain ⟨k,hjk,heq⟩ := tailMinimum_attained b hb j
  rw [heq]
  exact hN k (hj.trans hjk)

end HarmonicMeasure.Approximation
