module

public import HarmonicMeasure.DyadicCapacityBound

@[expose] public section


/-! A genuinely positive finite dimensional bound for the actual capacity
weights, proved before taking their real values in cumulative selections. -/
noncomputable section
open Filter Set Function MeasureTheory
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Approximation

def capacityWeightBound (d : ℕ) : ℝ :=
  ((newtonianCoefficient d)⁻¹*(2 : ℝ≥0∞)^(d-2)).toReal

 theorem capacityWeightBound_pos (d : ℕ) (hd : 3≤d) : 0<capacityWeightBound d := by
  have h0 : (newtonianCoefficient d)⁻¹*(2 : ℝ≥0∞)^(d-2)≠0 :=
    mul_ne_zero (ENNReal.inv_ne_zero.mpr (newtonianCoefficient_ne_top d hd))
      (pow_ne_zero _ (by norm_num))
  have hf : (newtonianCoefficient d)⁻¹*(2 : ℝ≥0∞)^(d-2)≠∞ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (newtonianCoefficient_pos d).ne') (by simp)
  exact ENNReal.toReal_pos h0 hf

 theorem normalizedCapacityTerm_toReal_le_bound (d : ℕ) (hd : 3≤d)
    (E : Set (GridSpace d)) (x : GridSpace d) (j : ℕ) :
    (normalizedCapacityTerm d E x 1 j).toReal≤capacityWeightBound d := by
  have hf : (newtonianCoefficient d)⁻¹*(2 : ℝ≥0∞)^(d-2)≠∞ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (newtonianCoefficient_pos d).ne') (by simp)
  exact ENNReal.toReal_mono hf (normalizedCapacityTerm_le_dimensional d hd E x j)

end HarmonicMeasure.Approximation
