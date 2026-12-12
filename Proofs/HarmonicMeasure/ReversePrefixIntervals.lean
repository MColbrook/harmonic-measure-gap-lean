module

public import HarmonicMeasure.ReversePrefixSums

@[expose] public section


/-! A cumulative reverse-prefix gap is bounded by the literal closed
integer interval sum. Both endpoints are retained and no weight is dropped. -/
noncomputable section
open Filter Set Function
open scoped BigOperators
namespace HarmonicMeasure.Approximation

 theorem reverse_prefix_gap_le_interval_sum (a : ℕ → ℝ) (ha : ∀ j,0≤a j)
    (p L m n : ℕ) (hmn : m≤n) (hnL : n≤L) :
    prefixSum (fun k => if k < L then a (p+L-k) else 0) n-
      prefixSum (fun k => if k < L then a (p+L-k) else 0) m≤
        ∑ j∈Finset.Icc (p+L-n) (p+L-m),a j := by
  rw [prefixSum_sub_eq_sum_Ico _ m n hmn]
  have hs : (Finset.Ico m n).image (fun k => p+L-k)⊆Finset.Icc (p+L-n) (p+L-m) := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hkm,hkn⟩ := Finset.mem_Ico.mp hk
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  calc
    _ = ∑ k∈Finset.Ico m n,a (p+L-k) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkL : k < L := (Finset.mem_Ico.mp hk).2.trans_le hnL
      change (if k < L then a (p+L-k) else 0)=a (p+L-k)
      rw [ite_eq_left hkL]
    _ = ∑ j∈(Finset.Ico m n).image (fun k => p+L-k),a j := by
      symm
      apply Finset.sum_image
      intro k hk l hl heq
      have hk0 := Finset.mem_Ico.mp hk
      have hl0 := Finset.mem_Ico.mp hl
      change p+L-k=p+L-l at heq
      omega
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => ha j)

end HarmonicMeasure.Approximation
