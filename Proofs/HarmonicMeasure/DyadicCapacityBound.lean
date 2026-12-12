module

public import HarmonicMeasure.CapacityBallBound
public import HarmonicMeasure.DyadicCapacitySum

@[expose] public section


/-! Every literal normalized dyadic capacity summand has one fixed finite
dimensional upper bound, uniformly in the source set, centre and level. -/
noncomputable section
open Filter Set Function MeasureTheory
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Approximation

 theorem normalizedCapacityTerm_le_dimensional (d : ℕ) (hd : 3≤d)
    (E : Set (GridSpace d)) (x : GridSpace d) (j : ℕ) :
    normalizedCapacityTerm d E x 1 j≤(newtonianCoefficient d)⁻¹*(2 : ℝ≥0∞)^(d-2) := by
  have hb := newtonianCapacityOn_le_ball_bound d hd
    (E∩Metric.closedBall x (dyadicRadius j)) x (dyadicRadius j) inter_subset_right
  have hp := mul_le_mul' (le_rfl : (2 : ℝ≥0∞)^((d-2)*j)≤_) hb
  change (2 : ℝ≥0∞)^((d-2)*j)*
    newtonianCapacityOn d (E∩Metric.closedBall x (1*dyadicRadius j))≤_
  rw [one_mul]
  apply hp.trans_eq
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ)≤2),ENNReal.ofReal_ofNat,mul_pow,
    ←ENNReal.ofReal_pow (dyadicRadius_pos j).le]
  calc
    _=((newtonianCoefficient d)⁻¹*(2 : ℝ≥0∞)^(d-2))*
      ((2 : ℝ≥0∞)^((d-2)*j)*ENNReal.ofReal ((dyadicRadius j)^(d-2))) := by ring
    _=_ := by rw [dyadic_scale_cancellation,mul_one]

 theorem normalizedCapacityTerm_ne_top (d : ℕ) (hd : 3≤d)
    (E : Set (GridSpace d)) (x : GridSpace d) (j : ℕ) :
    normalizedCapacityTerm d E x 1 j≠∞ := by
  apply ne_of_lt
  apply (normalizedCapacityTerm_le_dimensional d hd E x j).trans_lt
  exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.mpr (newtonianCoefficient_pos d).ne') (by simp))

end HarmonicMeasure.Approximation
