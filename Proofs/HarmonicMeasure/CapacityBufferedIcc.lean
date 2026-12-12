module

public import HarmonicMeasure.CapacityBufferedCovers

@[expose] public section


/-! Capacity buffer covers on literal closed integer intervals, including
empty physical bands. Empty or reversed bands cannot carry a positive
capacity threshold and are handled without an extra nonemptiness premise. -/
noncomputable section
open Filter Set Function MeasureTheory
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation

 theorem exists_capacity_buffered_cover_Icc (d : ℕ) (hd : 3≤d)
    (μ : Measure (GridSpace d)) [IsProbabilityMeasure μ]
    (E Z : Set (GridSpace d)) (p q N : ℕ) (hN : 0<N)
    (w : ℝ) (hDw : capacityWeightBound d≤w)
    (htotal : ∀ x∈Z,ENNReal.ofReal (10*(N : ℝ)*w)≤
      ∑ j∈Finset.Icc p q,normalizedCapacityTerm d E x 1 j) :
    ∃ U V W : Set (GridSpace d),IsOpen U ∧ IsOpen V ∧ IsOpen W ∧
      Z⊆U ∧ U⊆V ∧ V⊆W ∧ W⊆⋃ z : Z,Metric.ball (z : GridSpace d) (dyadicRadius p) ∧
      μ (W\U)≤ENNReal.ofReal (2/(N : ℝ)) ∧
      ∀ v∈V,∀ y,y∉W →
        ((2 : ℝ)^(w/capacityWeightBound d)-1)*dyadicRadius q≤dist y v := by
  by_cases hpq : p≤q
  · have hadd : p+(q-p)=q := Nat.add_sub_of_le hpq
    simpa only [hadd] using exists_capacity_buffered_cover d hd μ E Z p (q-p) N hN w hDw
      (by simpa only [hadd] using htotal)
  · have hZ : Z=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hb := htotal x hx
      have he : Finset.Icc p q=∅ := Finset.Icc_eq_empty_of_lt (by omega)
      rw [he,Finset.sum_empty] at hb
      have hNreal : (0 : ℝ)<N := by exact_mod_cast hN
      have hw : 0<w := (capacityWeightBound_pos d hd).trans_le hDw
      have hp : (0 : ENNReal)<ENNReal.ofReal (10*(N : ℝ)*w) :=
        ENNReal.ofReal_pos.mpr (by positivity)
      exact not_lt_of_ge hb hp
    refine ⟨∅,∅,∅,isOpen_empty,isOpen_empty,isOpen_empty,?_,Subset.rfl,Subset.rfl,
      empty_subset _,?_,?_⟩
    · simp [hZ]
    · simp
    · intro v hv
      exact False.elim hv

end HarmonicMeasure.Approximation
