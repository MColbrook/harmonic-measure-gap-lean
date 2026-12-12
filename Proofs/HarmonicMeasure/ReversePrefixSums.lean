module

public import HarmonicMeasure.BoundedPrefixSums

@[expose] public section


/-! Exact finite reverse-index identities for actual cumulative weights.
The largest-radius endpoint is separated explicitly rather than dropped. -/
noncomputable section
open Filter Set Function
open scoped BigOperators
namespace HarmonicMeasure.Approximation

 theorem sum_Icc_eq_reverse_prefix_add (a : ℕ → ℝ) (p L : ℕ) :
    (∑ j∈Finset.Icc p (p+L),a j)=
      prefixSum (fun k => if k<L then a (p+L-k) else 0) L+a p := by
  have hrev : (∑ k∈Finset.range (L+1),a (p+L-k))=∑ j∈Finset.Icc p (p+L),a j := by
    apply Finset.sum_bij (fun k _ => p+L-k)
    · intro k hk
      have hh := Finset.mem_range.mp hk
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    · intro k hk l hl heq
      have hk0 := Finset.mem_range.mp hk
      have hl0 := Finset.mem_range.mp hl
      change p+L-k=p+L-l at heq
      omega
    · intro j hj
      obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hj
      refine ⟨p+L-j,Finset.mem_range.mpr (by omega),?_⟩
      omega
    · intro k hk
      rfl
  have hp : prefixSum (fun k => if k<L then a (p+L-k) else 0) L=
      ∑ k∈Finset.range L,a (p+L-k) := by
    apply Finset.sum_congr rfl
    intro k hk
    change (if k < L then a (p+L-k) else 0)=a (p+L-k)
    rw [ite_eq_left (Finset.mem_range.mp hk)]
  rw [←hrev,Finset.sum_range_succ,←hp]
  congr 1
  congr 1
  omega

 theorem prefixSum_sub_eq_sum_Ico (a : ℕ → ℝ) (m n : ℕ) (hmn : m≤n) :
    prefixSum a n-prefixSum a m=∑ k∈Finset.Ico m n,a k := by
  have haux (l : ℕ) : prefixSum a (m+l)-prefixSum a m=∑ k∈Finset.Ico m (m+l),a k := by
    induction l with
    | zero => simp [prefixSum]
    | succ l ih =>
      have hset : Finset.Ico m (m+l+1)=insert (m+l) (Finset.Ico m (m+l)) := by
        ext k
        simp only [Finset.mem_Ico,Finset.mem_insert]
        omega
      rw [Nat.add_succ,prefixSum_succ,hset,Finset.sum_insert (by simp)]
      linarith only [ih]
  have heq : m+(n-m)=n := Nat.add_sub_of_le hmn
  simpa only [heq] using haux (n-m)

end HarmonicMeasure.Approximation
