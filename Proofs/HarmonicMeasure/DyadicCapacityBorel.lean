module

public import HarmonicMeasure.CompactCapacityCentres
public import HarmonicMeasure.DyadicCapacitySum

@[expose] public section


/-! The entire literal source capacity-threshold set is Borel. This is
separate from the earlier explicit useful-count Borel good sets, and now
follows from proved upper semicontinuity under moving closed balls. -/
noncomputable section
open Filter Set Function MeasureTheory
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Approximation

 theorem measurable_normalizedCapacityTerm (d : ℕ) (hd : 3≤d)
    (E : Set (GridSpace d)) (hE : IsCompact E) (a : ℝ) (j : ℕ) :
    Measurable (fun x => normalizedCapacityTerm d E x a j) := by
  exact (measurable_newtonianCapacityOn_inter_closedBall d hd E hE (a*dyadicRadius j)).const_mul
    ((2 : ℝ≥0∞)^((d-2)*j))

 theorem measurableSet_capacity_sum_threshold (d : ℕ) (hd : 3≤d)
    (E : Set (GridSpace d)) (hE : IsCompact E) (a : ℝ) (I : Finset ℕ) (W : ℝ≥0∞) :
    MeasurableSet {x | W≤∑ j∈I,normalizedCapacityTerm d E x a j} := by
  exact measurableSet_le measurable_const (Finset.measurable_sum I
    (fun j _ => measurable_normalizedCapacityTerm d hd E hE a j))

 theorem measurableSet_literal_capacity_rich_threshold (d : ℕ) (hd : 3≤d)
    (E : Set (GridSpace d)) (hE : IsCompact E) (c : ℝ) (n C0 : ℕ) :
    MeasurableSet {x | ENNReal.ofReal (c*(n : ℝ)/(Real.log (n : ℝ)/Real.log 2)^3)≤
      ∑ j∈Finset.Icc n (C0*n),(2 : ℝ≥0∞)^((d-2)*j)*
        newtonianCapacityOn d (E∩Metric.closedBall x (dyadicRadius j))} := by
  simpa only [normalizedCapacityTerm,one_mul] using
    measurableSet_capacity_sum_threshold d hd E hE 1 (Finset.Icc n (C0*n))
      (ENNReal.ofReal (c*(n : ℝ)/(Real.log (n : ℝ)/Real.log 2)^3))

end HarmonicMeasure.Approximation
