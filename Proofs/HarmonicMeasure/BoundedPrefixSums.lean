module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

@[expose] public section


/-! Actual prefix sums of bounded nonnegative weights. First crossings are
constructed by Nat.find with a proved bounded overshoot, not postulated. -/
noncomputable section
open Filter Set Function
open scoped BigOperators
namespace HarmonicMeasure.Approximation

def prefixSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k∈Finset.range n,a k

 theorem prefixSum_succ (a : ℕ → ℝ) (n : ℕ) :
    prefixSum a (n+1)=prefixSum a n+a n := Finset.sum_range_succ _ _

 theorem prefixSum_monotone (a : ℕ → ℝ) (ha : ∀ n,0≤a n) : Monotone (prefixSum a) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [prefixSum_succ]
  exact le_add_of_nonneg_right (ha n)

 theorem prefixSum_add_le (a : ℕ → ℝ) (D : ℝ) (ha : ∀ n,a n≤D) (m k : ℕ) :
    prefixSum a (m+k)≤prefixSum a m+(k : ℝ)*D := by
  induction k with
  | zero => simp only [Nat.add_zero,Nat.cast_zero,zero_mul,add_zero,le_refl]
  | succ k ih =>
    rw [Nat.add_succ,prefixSum_succ,Nat.cast_add,Nat.cast_one]
    linarith only [ih,ha (m+k)]

 theorem exists_first_prefix_crossing (a : ℕ → ℝ) (D : ℝ) (hD : 0≤D)
    (ha : ∀ n,a n≤D) (L : ℕ) (r : ℝ) (hr : 0≤r) (hL : r≤prefixSum a L) :
    ∃ m : ℕ,m≤L ∧ r≤prefixSum a m ∧ prefixSum a m≤r+D ∧
      ∀ k : ℕ,k < m → prefixSum a k<r := by
  by_cases hz : r=0
  · refine ⟨0,Nat.zero_le L,?_,?_,?_⟩
    · simp [prefixSum,hz]
    · simpa only [prefixSum,Finset.range_zero,Finset.sum_empty,hz,zero_add] using hD
    · intro k hk
      omega
  have hrp : 0<r := lt_of_le_of_ne hr (Ne.symm hz)
  have hex : ∃ m : ℕ,r≤prefixSum a m := ⟨L,hL⟩
  let m := Nat.find hex
  have hm : r≤prefixSum a m := Nat.find_spec hex
  have hmL : m≤L := Nat.find_min' hex hL
  have hmin (k : ℕ) (hk : k < m) : prefixSum a k<r := lt_of_not_ge (Nat.find_min hex hk)
  have hmpos : 0<m := by
    by_contra h
    have heq : m=0 := by omega
    rw [heq] at hm
    have hzero : prefixSum a 0=0 := by simp [prefixSum]
    rw [hzero] at hm
    exact not_lt_of_ge hm hrp
  have hpred := hmin (m-1) (by omega)
  have heq : prefixSum a m=prefixSum a (m-1)+a (m-1) := by
    rw [←prefixSum_succ]
    congr 1
    omega
  refine ⟨m,hmL,hm,?_,hmin⟩
  rw [heq]
  linarith only [hpred,ha (m-1)]

end HarmonicMeasure.Approximation
