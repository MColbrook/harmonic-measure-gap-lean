module

public import HarmonicMeasure.DyadicRegular
public import HarmonicMeasure.RegularLevelCounts

@[expose] public section


/-! Measurable actual numbers of regular dyadic levels, and their equality
with the tail-minimizer counts on the proved coercive data. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation

def dyadicRegularCount (d : ℕ) (μ : Measure (GridSpace d)) (t : ℝ) (n M : ℕ)
    (x : GridSpace d) : ℕ :=
  ((Finset.Ico n M).filter (fun j => x∈dyadicRegular d μ t j)).card

 theorem dyadicRegularCount_eq_sum (d : ℕ) (μ : Measure (GridSpace d)) (t : ℝ)
    (n M : ℕ) (x : GridSpace d) :
    dyadicRegularCount d μ t n M x=
      ∑ j∈Finset.Ico n M,if x∈dyadicRegular d μ t j then 1 else 0 := by
  unfold dyadicRegularCount
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]

 theorem measurable_dyadicRegularCount (d : ℕ) (μ : Measure (GridSpace d)) (t : ℝ)
    (n M : ℕ) : Measurable (dyadicRegularCount d μ t n M) := by
  rw [show dyadicRegularCount d μ t n M=(fun x =>
    ∑ j∈Finset.Ico n M,if x∈dyadicRegular d μ t j then (1 : ℕ) else 0) from
      funext (dyadicRegularCount_eq_sum d μ t n M)]
  exact Finset.measurable_sum _ (fun j _ =>
    Measurable.ite (measurableSet_dyadicRegular d μ t j) measurable_const measurable_const)

 theorem measurableSet_dyadicRegularCount_le (d : ℕ) (μ : Measure (GridSpace d)) (t : ℝ)
    (n M : ℕ) (A : ℝ) :
    MeasurableSet {x | (dyadicRegularCount d μ t n M x : ℝ)≤A} := by
  exact measurableSet_le
    ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
      (measurable_dyadicRegularCount d μ t n M)) measurable_const

 theorem dyadicRegularCount_eq_tail_count (d : ℕ) (μ : Measure (GridSpace d)) (t : ℝ)
    (n M : ℕ) (x : GridSpace d) (hb : Tendsto (dyadicDrift d μ t x) atTop atTop) :
    dyadicRegularCount d μ t n M x=(regularIndices (dyadicDrift d μ t x) n M).card := by
  unfold dyadicRegularCount regularIndices
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro j hj
  exact mem_dyadicRegular_iff_tailMinimum d μ t j x hb

end HarmonicMeasure.Approximation
