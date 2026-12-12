module

public import HarmonicMeasure.CapacityRealWeights
public import HarmonicMeasure.ReversePrefixIntervals
public import HarmonicMeasure.SpacedPrefixCrossings

@[expose] public section


/-! Genuine first cumulative selections from actual finite capacity weights.
Only the largest-radius endpoint is separated; its proved dimensional bound
absorbs that endpoint while preserving the source normalization10*N*w. -/
noncomputable section
open Filter Set Function MeasureTheory
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation

def capacityReverseWeight (d : ℕ) (E : Set (GridSpace d)) (x : GridSpace d)
    (p L k : ℕ) : ℝ :=
  if k < L then (normalizedCapacityTerm d E x 1 (p+L-k)).toReal else 0

 theorem capacityReverseWeight_bounds (d : ℕ) (hd : 3≤d) (E : Set (GridSpace d))
    (x : GridSpace d) (p L k : ℕ) :
    0≤capacityReverseWeight d E x p L k ∧ capacityReverseWeight d E x p L k≤capacityWeightBound d := by
  dsimp only [capacityReverseWeight]
  split_ifs
  · exact ⟨ENNReal.toReal_nonneg,normalizedCapacityTerm_toReal_le_bound d hd E x _⟩
  · exact ⟨le_rfl,(capacityWeightBound_pos d hd).le⟩

 theorem exists_capacity_crossing_indices (d : ℕ) (hd : 3≤d)
    (E : Set (GridSpace d)) (x : GridSpace d) (p L N : ℕ) (hN : 0<N)
    (w : ℝ) (hDw : capacityWeightBound d≤w)
    (htotal : ENNReal.ofReal (10*(N : ℝ)*w)≤
      ∑ j∈Finset.Icc p (p+L),normalizedCapacityTerm d E x 1 j) :
    ∃ m : Fin (3*N+1) → ℕ,(∀ i,m i≤L) ∧ StrictMono m ∧
      ∀ i j,i < j → w/capacityWeightBound d≤(((m j-m i : ℕ) : ℝ)) ∧
        ENNReal.ofReal w≤∑ r∈Finset.Icc (p+L-m j) (p+L-m i),normalizedCapacityTerm d E x 1 r := by
  have hD := capacityWeightBound_pos d hd
  have hw : 0<w := hD.trans_le hDw
  let a : ℕ → ℝ := capacityReverseWeight d E x p L
  have ha0 (k : ℕ) : 0≤a k := (capacityReverseWeight_bounds d hd E x p L k).1
  have haD (k : ℕ) : a k≤capacityWeightBound d := (capacityReverseWeight_bounds d hd E x p L k).2
  have hfin : (∑ j∈Finset.Icc p (p+L),normalizedCapacityTerm d E x 1 j)≠∞ :=
    ENNReal.sum_ne_top.mpr (fun j _ => normalizedCapacityTerm_ne_top d hd E x j)
  have hreal := ENNReal.toReal_mono hfin htotal
  rw [ENNReal.toReal_ofReal (by positivity : 0≤10*(N : ℝ)*w),
    ENNReal.toReal_sum (fun j _ => normalizedCapacityTerm_ne_top d hd E x j)] at hreal
  have heq := sum_Icc_eq_reverse_prefix_add (fun j => (normalizedCapacityTerm d E x 1 j).toReal) p L
  change (∑ j∈Finset.Icc p (p+L),(normalizedCapacityTerm d E x 1 j).toReal)=
    prefixSum a L+(normalizedCapacityTerm d E x 1 p).toReal at heq
  rw [heq] at hreal
  have hlast := normalizedCapacityTerm_toReal_le_bound d hd E x p
  have hNr : (1 : ℝ)≤N := by exact_mod_cast hN
  have hNw := mul_le_mul_of_nonneg_right hNr hw.le
  have hpref : 6*(N : ℝ)*w≤prefixSum a L := by nlinarith only [hreal,hlast,hDw,hNw,hw]
  obtain ⟨m,hm,hmono,hgap⟩ := exists_spaced_prefix_crossings a (capacityWeightBound d) w hD hDw ha0 haD N L hpref
  refine ⟨m,fun i => (hm i).1,hmono,?_⟩
  intro i j hij
  refine ⟨(hgap i j hij).1,?_⟩
  have hinterval := reverse_prefix_gap_le_interval_sum
    (fun r => (normalizedCapacityTerm d E x 1 r).toReal) (fun _ => ENNReal.toReal_nonneg)
    p L (m i) (m j) (hmono hij).le (hm j).1
  change prefixSum a (m j)-prefixSum a (m i)≤
    ∑ r∈Finset.Icc (p+L-m j) (p+L-m i),(normalizedCapacityTerm d E x 1 r).toReal at hinterval
  have hb : w≤∑ r∈Finset.Icc (p+L-m j) (p+L-m i),(normalizedCapacityTerm d E x 1 r).toReal :=
    (hgap i j hij).2.trans hinterval
  have hf : (∑ r∈Finset.Icc (p+L-m j) (p+L-m i),normalizedCapacityTerm d E x 1 r)≠∞ :=
    ENNReal.sum_ne_top.mpr (fun r _ => normalizedCapacityTerm_ne_top d hd E x r)
  have hh := ENNReal.ofReal_le_ofReal hb
  rw [←ENNReal.toReal_sum (fun r _ => normalizedCapacityTerm_ne_top d hd E x r),
    ENNReal.ofReal_toReal hf] at hh
  exact hh

end HarmonicMeasure.Approximation
