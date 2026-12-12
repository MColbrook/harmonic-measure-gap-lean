module

public import HarmonicMeasure.BoundedPrefixSums

@[expose] public section


/-! A genuinely chosen sequence of3N+1 first cumulative crossings.
Bounded summands force both a fixed cumulative mass gap and a quantitative
integer-index gap, the source of the exponential dyadic radius separation. -/
noncomputable section
open Filter Set Function
open scoped BigOperators
namespace HarmonicMeasure.Approximation

 theorem exists_spaced_prefix_crossings (a : ℕ → ℝ) (D w : ℝ)
    (hD : 0<D) (hDw : D≤w) (ha0 : ∀ n,0≤a n) (haD : ∀ n,a n≤D)
    (N L : ℕ) (hTotal : 6*(N : ℝ)*w≤prefixSum a L) :
    ∃ m : Fin (3*N+1) → ℕ,
      (∀ i,m i≤L ∧ 2*(i.val : ℝ)*w≤prefixSum a (m i) ∧
        prefixSum a (m i)≤2*(i.val : ℝ)*w+D) ∧
      StrictMono m ∧ ∀ i j,i < j →
        w/D≤(((m j-m i : ℕ) : ℝ)) ∧ w≤prefixSum a (m j)-prefixSum a (m i) := by
  have hw : 0<w := hD.trans_le hDw
  have hex (i : Fin (3*N+1)) : ∃ m : ℕ,m≤L ∧
      2*(i.val : ℝ)*w≤prefixSum a m ∧ prefixSum a m≤2*(i.val : ℝ)*w+D ∧
        ∀ k : ℕ,k < m → prefixSum a k<2*(i.val : ℝ)*w := by
    have hiN : i.val≤3*N := by have := i.isLt;omega
    have hiR : (i.val : ℝ)≤3*(N : ℝ) := by exact_mod_cast hiN
    have hbound : 2*(i.val : ℝ)*w≤6*(N : ℝ)*w := by
      have hh := mul_le_mul_of_nonneg_right hiR hw.le
      have hNw := mul_nonneg (Nat.cast_nonneg N : (0 : ℝ)≤N) hw.le
      nlinarith only [hh,hNw]
    exact exists_first_prefix_crossing a D hD.le haD L _ (by positivity) (hbound.trans hTotal)
  let m : Fin (3*N+1) → ℕ := fun i => Classical.choose (hex i)
  have hm (i : Fin (3*N+1)) := Classical.choose_spec (hex i)
  have hgap (i j : Fin (3*N+1)) (hij : i < j) :
      prefixSum a (m i)+w≤prefixSum a (m j) := by
    have hiR : (i.val : ℝ)+1≤j.val := by
      exact_mod_cast (show i.val+1≤j.val from hij)
    have hh := mul_le_mul_of_nonneg_right hiR hw.le
    have hi := (hm i).2.2.1
    have hj := (hm j).2.1
    change prefixSum a (m i)≤2*(i.val : ℝ)*w+D at hi
    change 2*(j.val : ℝ)*w≤prefixSum a (m j) at hj
    nlinarith only [hh,hi,hj,hDw]
  have hmono : StrictMono m := by
    intro i j hij
    by_contra h
    have hji : m j≤m i := le_of_not_gt h
    have hp := prefixSum_monotone a ha0 hji
    have hg := hgap i j hij
    linarith only [hp,hg,hw]
  refine ⟨m,fun i => ⟨(hm i).1,(hm i).2.1,(hm i).2.2.1⟩,hmono,?_⟩
  intro i j hij
  have hmi := hmono hij
  have hLip := prefixSum_add_le a D haD (m i) (m j-m i)
  have heq : m i+(m j-m i)=m j := Nat.add_sub_of_le hmi.le
  rw [heq] at hLip
  have hg := hgap i j hij
  constructor
  · apply (div_le_iff₀ hD).mpr
    linarith only [hLip,hg]
  · linarith only [hg]

end HarmonicMeasure.Approximation
