module

public import HarmonicMeasure.SelfSimilarCoding
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic

@[expose] public section


/-!
# Geometry of genuine variable-ratio similarity coding

The common positive first-generation gap is derived from compactness and
actual separation, reusing pinned Mathlib's compact/closed-set distance lemma.
Exact tail factorization proves the two-sided common-prefix distance bounds
at manuscript line784. The lower bound is not a coding hypothesis. A weighted
prefix metric and exact-dimensionality conclusion are separate constructions.
-/

noncomputable section
open Set Function Metric
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.SelfSimilar.SimilaritySystem
variable {I X : Type*} [Fintype I] [MetricSpace X] [Nontrivial X]
variable (S : SimilaritySystem I X)

/-- Compact separated first-generation images have a genuine common positive distance gap. -/
theorem exists_uniform_separation : ∃ δ : ℝ, 0 < δ ∧
    ∀ i j : I, i ≠ j → ∀ u ∈ S.carrier, ∀ v ∈ S.carrier,
      δ ≤ dist (S.maps i u) (S.maps j v) := by
  have hpair (i j : I) : ∃ d : ℝ, 0 < d ∧
      (i ≠ j → ∀ u ∈ S.carrier, ∀ v ∈ S.carrier,
        d < dist (S.maps i u) (S.maps j v)) := by
    by_cases hij : i = j
    · exact ⟨1, by norm_num, fun hn => False.elim (hn hij)⟩
    obtain ⟨d, hd, hg⟩ := Metric.exists_pos_forall_lt_edist
      (S.compact.image (Dilation.lipschitzWith (f := S.maps i)).continuous)
      (S.compact.image (Dilation.lipschitzWith (f := S.maps j)).continuous).isClosed
      (S.separated hij)
    refine ⟨d, by exact_mod_cast hd, ?_⟩
    intro _ u hu v hv
    have h := hg (S.maps i u) ⟨u, hu, rfl⟩ (S.maps j v) ⟨v, hv, rfl⟩
    rw [edist_nndist] at h
    exact_mod_cast h
  choose d hd hg using (fun ij : I × I => hpair ij.1 ij.2)
  let A : ℝ := 1 + ∑ ij : I × I, 1 / d ij
  have hsum : 0 ≤ ∑ ij : I × I, 1 / d ij :=
    Finset.sum_nonneg (fun ij _ => (one_div_pos.mpr (hd ij)).le)
  have hA : 0 < A := by dsimp [A]; linarith
  refine ⟨1/A, one_div_pos.mpr hA, ?_⟩
  intro i j hij u hu v hv
  have hi := Finset.single_le_sum (s := Finset.univ) (f := fun ij : I × I => 1 / d ij)
    (fun ij _ => (one_div_pos.mpr (hd ij)).le) (Finset.mem_univ (i,j))
  have hm := mul_le_mul_of_nonneg_right hi (hd (i,j)).le
  have hc : (1 / d (i,j))*d (i,j)=1 := div_mul_cancel₀ _ (hd (i,j)).ne'
  have hδ : 1/A ≤ d (i,j) := by
    apply (div_le_iff₀ hA).mpr
    dsimp [A]
    nlinarith [hm, hc, hd (i,j)]
  exact hδ.trans (hg (i,j) hij u hu v hv).le

variable [CompleteSpace X]

def codeTail (n : ℕ) (x : ℕ → I) : ℕ → I := fun k => x (n+k)

theorem codeTail_eq_prepend (n : ℕ) (x : ℕ → I) :
    codeTail n x = prepend (x n) (codeTail (n+1) x) := by
  funext k
  cases k with
  | zero => simp [codeTail, prepend]
  | succ k => simp [codeTail, prepend, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- Exact factorization through the product of the actual first n contraction ratios. -/
theorem coding_eq_wordMap_tail (x : ℕ → I) (n : ℕ) :
    S.coding x = S.wordMap (PiNat.res x n) (S.coding (codeTail n x)) := by
  induction n with
  | zero =>
    have ht : codeTail 0 x = x := by
      funext k
      simp only [codeTail, Nat.zero_add]
    change S.coding x = S.coding (codeTail 0 x)
    rw [ht]
  | succ n ih =>
    rw [ih]
    have heq : S.coding (codeTail n x) = S.maps (x n) (S.coding (codeTail (n+1) x)) := by
      conv_lhs => rw [codeTail_eq_prepend, S.coding_prepend]
    rw [heq]
    rfl

theorem coding_dist_eq_prefix (x y : ℕ → I) (n : ℕ)
    (hprefix : PiNat.res x n = PiNat.res y n) :
    dist (S.coding x) (S.coding y) = (S.wordRatio (PiNat.res x n) : ℝ) *
      dist (S.coding (codeTail n x)) (S.coding (codeTail n y)) := by
  rw [S.coding_eq_wordMap_tail x n, S.coding_eq_wordMap_tail y n, ← hprefix]
  rw [Dilation.dist_eq (f := S.wordMap (PiNat.res x n)), S.wordMap_ratio]

theorem coding_dist_le_prefix (x y : ℕ → I) (n : ℕ)
    (hprefix : PiNat.res x n = PiNat.res y n) :
    dist (S.coding x) (S.coding y) ≤ (S.wordRatio (PiNat.res x n) : ℝ) * diam S.carrier := by
  rw [S.coding_dist_eq_prefix x y n hprefix]
  apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg _)
  exact Metric.dist_le_diam_of_mem'
    (Metric.isBounded_iff_ediam_ne_top.mp S.compact.isBounded)
    (S.coding_mem_carrier _) (S.coding_mem_carrier _)

theorem coding_dist_ge_prefix_of_separation (δ : ℝ)
    (hδ : ∀ i j : I, i ≠ j → ∀ u ∈ S.carrier, ∀ v ∈ S.carrier,
      δ ≤ dist (S.maps i u) (S.maps j v))
    (x y : ℕ → I) (n : ℕ) (hprefix : PiNat.res x n = PiNat.res y n)
    (hnext : x n ≠ y n) :
    (S.wordRatio (PiNat.res x n) : ℝ)*δ ≤ dist (S.coding x) (S.coding y) := by
  rw [S.coding_dist_eq_prefix x y n hprefix]
  apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg _)
  have hx : S.coding (codeTail n x) = S.maps (x n) (S.coding (codeTail (n+1) x)) := by
    conv_lhs => rw [codeTail_eq_prepend, S.coding_prepend]
  have hy : S.coding (codeTail n y) = S.maps (y n) (S.coding (codeTail (n+1) y)) := by
    conv_lhs => rw [codeTail_eq_prepend, S.coding_prepend]
  rw [hx, hy]
  exact hδ _ _ hnext _ (S.coding_mem_carrier _) _ (S.coding_mem_carrier _)

/-- The actual coding is uniformly comparable with the variable-ratio common-prefix distance. -/
theorem exists_coding_prefix_bounds : ∃ δ : ℝ, 0 < δ ∧
    ∀ (x y : ℕ → I) (n : ℕ), PiNat.res x n = PiNat.res y n → x n ≠ y n →
      (S.wordRatio (PiNat.res x n) : ℝ)*δ ≤ dist (S.coding x) (S.coding y) ∧
      dist (S.coding x) (S.coding y) ≤ (S.wordRatio (PiNat.res x n) : ℝ)*diam S.carrier := by
  obtain ⟨δ, hδ, hsep⟩ := S.exists_uniform_separation
  exact ⟨δ, hδ, fun x y n hp hn =>
    ⟨S.coding_dist_ge_prefix_of_separation δ hsep x y n hp hn,
      S.coding_dist_le_prefix x y n hp⟩⟩

end HarmonicMeasure.SelfSimilar.SimilaritySystem

