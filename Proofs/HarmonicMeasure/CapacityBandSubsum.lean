module

public import HarmonicMeasure.CapacityRealWeights
public import HarmonicMeasure.CapacityRadiusIntervals
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Nat.ModEq

@[expose] public section


/-! Actual weighted endpoint deletion and residue selection for the dyadic
capacity bands. Mathlib's weighted finite pigeonhole principle is reused.
The deleted weight is bounded explicitly; no retained-sum or spacing
conclusion is assumed. -/
noncomputable section
open Set Filter Function MeasureTheory
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology BigOperators Classical
namespace HarmonicMeasure.Approximation

theorem exists_residue_weight_subsum (I : Finset ℕ) (a : ℕ → ℝ)
    (m : ℕ) (hm : 0 < m) :
    ∃ r : ℕ,r < m ∧ (∑ j∈I,a j)/(m : ℝ) ≤ ∑ j∈I.filter (fun j => j%m=r),a j := by
  have hmreal : (m : ℝ)≠0 := by exact_mod_cast hm.ne'
  have hsum : (Finset.range m).card • ((∑ j∈I,a j)/(m : ℝ)) ≤ ∑ j∈I,a j := by
    simp only [Finset.card_range,nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hmreal]
  obtain ⟨r,hr,hweight⟩ := Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum
    (s := I) (t := Finset.range m) (f := fun j => j%m) (w := a)
    (fun j _ => Finset.mem_range.mpr (Nat.mod_lt j hm))
    ⟨0,Finset.mem_range.mpr hm⟩ hsum
  exact ⟨r,Finset.mem_range.mp hr,hweight⟩

theorem residue_indices_gap (m r i j : ℕ) (hi : i%m=r) (hj : j%m=r) (hij : i < j) :
    i+m ≤ j := by
  have hmod : Nat.ModEq m i j := hi.trans hj.symm
  have hdvd : m∣j-i := hmod.dvd'
  have hgap : m ≤ j-i := Nat.le_of_dvd (by omega) hdvd
  omega

theorem weighted_Icc_delete_endpoints (a : ℕ → ℝ) (D : ℝ)
    (ha0 : ∀ j,0 ≤ a j) (haD : ∀ j,a j ≤ D) (p q l : ℕ) :
    (∑ j∈Finset.Icc p q,a j) ≤ (∑ j∈Finset.Icc (p+l) (q-l),a j)+2*(l : ℝ)*D := by
  let T := Finset.Ico p (p+l)∪Finset.Ioc (q-l) q
  let J := Finset.Icc (p+l) (q-l)
  have hCover : Finset.Icc p q⊆J∪T := by
    intro j hj
    obtain ⟨hjp,hjq⟩ := Finset.mem_Icc.mp hj
    by_cases hlow : j < p+l
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr
        (Or.inl (Finset.mem_Ico.mpr ⟨hjp,hlow⟩))))
    · by_cases hhigh : j ≤ q-l
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_Icc.mpr ⟨by omega,hhigh⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr
          (Or.inr (Finset.mem_Ioc.mpr ⟨by omega,hjq⟩))))
  have hDis : Disjoint J T := by
    apply Finset.disjoint_left.mpr
    intro j hj hT
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hj
    rcases Finset.mem_union.mp hT with hleft|hright
    · have hlt := (Finset.mem_Ico.mp hleft).2
      omega
    · have hgt := (Finset.mem_Ioc.mp hright).1
      omega
  have hcard : T.card ≤ 2*l := by
    have h := Finset.card_union_le (Finset.Ico p (p+l)) (Finset.Ioc (q-l) q)
    simp only [Nat.card_Ico,Nat.card_Ioc] at h
    dsimp only [T]
    omega
  have hD : 0 ≤ D := (ha0 0).trans (haD 0)
  have hT : (∑ j∈T,a j) ≤ 2*(l : ℝ)*D := by
    calc
      _ ≤ ∑ _j∈T,D := Finset.sum_le_sum (fun j _ => haD j)
      _ = (T.card : ℝ)*D := by simp only [Finset.sum_const,nsmul_eq_mul]
      _ ≤ (2*l : ℕ)*D := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hD
      _ = _ := by push_cast;ring
  calc
    _ ≤ ∑ j∈J∪T,a j := Finset.sum_le_sum_of_subset_of_nonneg hCover (fun j _ _ => ha0 j)
    _ = (∑ j∈J,a j)+(∑ j∈T,a j) := Finset.sum_union hDis
    _ ≤ _ := add_le_add le_rfl hT

theorem exists_spaced_capacity_subsum (d : ℕ) (hd : 3 ≤ d)
    (E : Set (GridSpace d)) (x : GridSpace d) (p q l m : ℕ) (hm : 0 < m)
    (w : ℝ) (hw : 0 ≤ w)
    (hTotal : ENNReal.ofReal w ≤ ∑ j∈Finset.Icc p q,normalizedCapacityTerm d E x 1 j) :
    ∃ r : ℕ,r < m ∧
      (w-2*(l : ℝ)*capacityWeightBound d)/(m : ℝ) ≤
        ∑ j∈(Finset.Icc (p+l) (q-l)).filter (fun j => j%m=r),
          (normalizedCapacityTerm d E x 1 j).toReal ∧
      ∀ i∈(Finset.Icc (p+l) (q-l)).filter (fun j => j%m=r),
        ∀ j∈(Finset.Icc (p+l) (q-l)).filter (fun j => j%m=r),i < j → i+m ≤ j := by
  let a := fun j => (normalizedCapacityTerm d E x 1 j).toReal
  have hfinite := ENNReal.sum_ne_top.mpr (fun j (_ : j∈Finset.Icc p q) => normalizedCapacityTerm_ne_top d hd E x j)
  have hReal := ENNReal.toReal_mono hfinite hTotal
  rw [ENNReal.toReal_ofReal hw,ENNReal.toReal_sum
    (fun j (_ : j∈Finset.Icc p q) => normalizedCapacityTerm_ne_top d hd E x j)] at hReal
  have hTrim := weighted_Icc_delete_endpoints a (capacityWeightBound d)
    (fun _ => ENNReal.toReal_nonneg) (normalizedCapacityTerm_toReal_le_bound d hd E x) p q l
  obtain ⟨r,hr,hsub⟩ := exists_residue_weight_subsum (Finset.Icc (p+l) (q-l)) a m hm
  refine ⟨r,hr,?_,?_⟩
  · apply le_trans ?_ hsub
    apply div_le_div_of_nonneg_right _ (by positivity)
    dsimp only [a] at hTrim
    linarith only [hReal,hTrim]
  · intro i hi j hj hij
    exact residue_indices_gap m r i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 hij

end HarmonicMeasure.Approximation
