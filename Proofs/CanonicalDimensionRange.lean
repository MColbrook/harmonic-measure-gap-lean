module

public import PotentialDimension
public import NewtonianCanonicalProbability
public import HarmonicMeasure.MeasureDimension
public import Mathlib.Topology.MetricSpace.HausdorffDimension

@[expose] public section


/-! Actual finite ambient dimension bounds and genuine finite-energy lower
bounds for canonical probabilities. These discharge the real-liminf finite
upper-bound condition without using the stronger harmonic-measure theorem. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped NNReal ENNReal
namespace HarmonicMeasure.Potential

theorem upperHausdorffDim_euclidean_le (d : ℕ) (μ : Measure (Euclidean d)) :
    HarmonicMeasure.upperHausdorffDim μ ≤ (d : ENNReal) := by
  calc
    HarmonicMeasure.upperHausdorffDim μ ≤ dimH (univ : Set (Euclidean d)) :=
      HarmonicMeasure.upperHausdorffDim_le_univ μ
    _ = (d : ENNReal) := by rw [Real.dimH_univ_eq_finrank]; simp [Euclidean]

theorem finiteNewtonianEnergy_dimension_range
    (d : ℕ) (hd : 3 ≤ d) (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) (hEnergy : newtonianEnergy d μ ≠ ∞) :
    ((d-2 : ℕ) : ENNReal) ≤ HarmonicMeasure.upperHausdorffDim μ ∧
      HarmonicMeasure.upperHausdorffDim μ ≠ ∞ ∧
      (d : ℝ)-2 ≤ (HarmonicMeasure.upperHausdorffDim μ).toReal ∧
      (HarmonicMeasure.upperHausdorffDim μ).toReal ≤ (d : ℝ) := by
  have hLower := finiteNewtonianEnergy_dimension_lower_nat d hd μ hμ hEnergy
  have hUpper := upperHausdorffDim_euclidean_le d μ
  have hTop : HarmonicMeasure.upperHausdorffDim μ ≠ ∞ :=
    ne_of_lt (hUpper.trans_lt (by simp))
  have hLoReal := ENNReal.toReal_mono hTop hLower
  have hHiReal := ENNReal.toReal_mono (by simp : (d : ENNReal) ≠ ∞) hUpper
  have hCast : ((d-2 : ℕ) : ℝ) = (d : ℝ)-2 := by
    rw [Nat.cast_sub (show 2 ≤ d by omega)]
    norm_num
  simp only [ENNReal.toReal_natCast] at hLoReal hHiReal
  rw [hCast] at hLoReal
  exact ⟨hLower,hTop,hLoReal,hHiReal⟩

theorem canonicalEquilibriumProbability_dimension_range
    (d : ℕ) [NeZero d] (hd : 3 ≤ d)
    (E : Set (Euclidean d)) (hE : IsCompact E) (hcap : newtonianCapacityOn d E ≠ 0) :
    ((d-2 : ℕ) : ENNReal) ≤ HarmonicMeasure.upperHausdorffDim
      (canonicalEquilibriumProbability d hd E hE hcap : Measure (Euclidean d)) ∧
    HarmonicMeasure.upperHausdorffDim
      (canonicalEquilibriumProbability d hd E hE hcap : Measure (Euclidean d)) ≠ ∞ ∧
    (d : ℝ)-2 ≤ (HarmonicMeasure.upperHausdorffDim
      (canonicalEquilibriumProbability d hd E hE hcap : Measure (Euclidean d))).toReal ∧
    (HarmonicMeasure.upperHausdorffDim
      (canonicalEquilibriumProbability d hd E hE hcap : Measure (Euclidean d))).toReal ≤ (d : ℝ) := by
  let μ : Measure (Euclidean d) := canonicalEquilibriumProbability d hd E hE hcap
  let : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
  have hμ : μ ≠ 0 := by
    intro heq
    have hu : μ univ = 1 := measure_univ
    have hfalse : (0 : ENNReal) = 1 := by simpa [heq] using hu
    exact zero_ne_one hfalse
  have hEnergy : newtonianEnergy d μ ≠ ∞ := by
    dsimp only [μ]
    rw [canonicalEquilibriumProbability_energy]
    exact ENNReal.inv_ne_top.mpr hcap
  exact finiteNewtonianEnergy_dimension_range d hd μ hμ hEnergy

end HarmonicMeasure.Potential
