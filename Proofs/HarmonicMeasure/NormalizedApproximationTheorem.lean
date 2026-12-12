module

public import HarmonicMeasure.RichApproximationFamily
public import HarmonicMeasure.NormalizedApproximationDiagonal
public import HarmonicMeasure.NormalizedApproximationBase
public import CanonicalDimensionRange
public import ApproximationExponents

@[expose] public section


/-! Full normalized compact-source approximation: the actual canonical
Hausdorff dimension determines the branch. Both branches construct actual
self-similar laws with all prescribed geometry and convergence conclusions. -/
noncomputable section
open Filter Set Function MeasureTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

set_option backward.isDefEq.respectTransparency false in
 theorem exists_normalized_selfSimilar_approximation
    (d : ℕ) [NeZero d] (hd : 3 ≤ d)
    (E : Set (GridSpace d)) (hE : IsCompact E) (hcapE : newtonianCapacityOn d E≠0)
    (hz : ∀ x∈E,‖x‖ ≤ (1/4 : ℝ)) (A : ℕ → ℝ) (hA : ∀ j,2 ≤ A j) :
    Nonempty (NormalizedSelfSimilarApproximation d hd E hE hcapE A
      (HarmonicMeasure.upperHausdorffDim
        (canonicalEquilibriumProbability d hd E hE hcapE : Measure (GridSpace d))).toReal) := by
  let α := HarmonicMeasure.upperHausdorffDim
    (canonicalEquilibriumProbability d hd E hE hcapE : Measure (GridSpace d))
  have hRange := canonicalEquilibriumProbability_dimension_range d hd E hE hcapE
  have hTop : α≠⊤ := hRange.2.1
  by_cases hLow : α.toReal ≤ (d : ℝ)-2
  · exact exists_normalized_approximation_below_newtonian_exponent d hd E hE hcapE hz A hA α.toReal hLow
  · have hCast : ((d-2 : ℕ) : ℝ)=(d : ℝ)-2 := by
      rw [Nat.cast_sub (show 2 ≤ d by omega)]
      norm_num
    have hHigh : ((d-2 : ℕ) : ℝ) < α.toReal := by
      rw [hCast]
      exact lt_of_not_ge hLow
    obtain ⟨s,hStrict,hBounds,hLimit⟩ := exists_nnreal_exponents_approach_from_above
      ((d-2 : ℕ) : ℝ) α.toReal (Nat.cast_nonneg _) hHigh
    have hDim (j : ℕ) : (s j : ENNReal)<α := by
      apply (ENNReal.toReal_lt_toReal (by simp) hTop).mp
      simpa only [ENNReal.coe_toReal] using (hBounds j).2
    have hFamilies (j : ℕ) : ∃ M0 : ℝ,0 < M0 ∧ ∀ η : ℝ,0 < η →
        Nonempty (NormalizedDimensionalApproximation d hd E hE hcapE (s j : ℝ)
          (4*(s j : ℝ)*η/M0)) :=
      exists_rich_normalized_dimensional_families d hd E hE hcapE hz (s j) (hBounds j).1 (hDim j)
    choose M0 hM0 hFamily using hFamilies
    exact exists_normalized_approximation_of_dimensional_families d hd E hE hcapE hz A hA
      (fun j => (s j : ℝ)) M0 α.toReal (fun j => (s j).coe_nonneg) hM0 hLimit hFamily

end HarmonicMeasure.Approximation
