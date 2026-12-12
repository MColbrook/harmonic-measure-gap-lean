module

public import HarmonicMeasure.CapacityRealWeights
public import NewtonianEquilibrium

@[expose] public section


/-! Exact real forms of the actual ENNReal capacity weights. Capacity of
an empty compact is separated before using the existing nonempty theorem;
no infinity is silently sent to zero in a monotonicity step. -/
noncomputable section
open Set Filter Function MeasureTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology BigOperators Classical
namespace HarmonicMeasure.Approximation

theorem compact_capacity_ne_top (d : ℕ) (A : Set (Euclidean d)) (hA : IsCompact A) :
    newtonianCapacityOn d A≠⊤ := by
  by_cases h : A.Nonempty
  · exact newtonianCapacityOn_ne_top d A hA h
  · have heq : A=∅ := Set.not_nonempty_iff_eq_empty.mp h
    rw [heq,newtonianCapacityOn_empty]
    exact ENNReal.zero_ne_top

theorem normalizedCapacityTerm_toReal_eq_div_power (d : ℕ)
    (E : Set (GridSpace d)) (x : GridSpace d) (j : ℕ) :
    (normalizedCapacityTerm d E x 1 j).toReal=
      (newtonianCapacityOn d (E∩Metric.closedBall x (dyadicRadius j))).toReal/(dyadicRadius j)^(d-2) := by
  rw [normalizedCapacityTerm,one_mul,ENNReal.toReal_mul,ENNReal.toReal_pow]
  norm_num only [ENNReal.toReal_ofNat]
  apply (eq_div_iff (pow_ne_zero _ (dyadicRadius_pos j).ne')).mpr
  have hCancel := congrArg ENNReal.toReal (dyadic_scale_cancellation (d-2) j)
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (pow_nonneg (dyadicRadius_pos j).le (d-2)),ENNReal.toReal_one] at hCancel
  calc
    _ = (newtonianCapacityOn d (E∩Metric.closedBall x (dyadicRadius j))).toReal*
        ((2 : ℝ)^((d-2)*j)*(dyadicRadius j)^(d-2)) := by ring
    _ = _ := by rw [hCancel,mul_one]

theorem capacity_ratio_real_lower (d : ℕ) (A T : Set (Euclidean d))
    (hT : IsCompact T) (C L : ENNReal)
    (hCap : newtonianCapacityOn d A/(C*L^(d-2)) ≤ newtonianCapacityOn d T) :
    (newtonianCapacityOn d A).toReal/(C.toReal*L.toReal^(d-2)) ≤ (newtonianCapacityOn d T).toReal := by
  have h := ENNReal.toReal_mono (compact_capacity_ne_top d T hT) hCap
  simpa only [ENNReal.toReal_div,ENNReal.toReal_mul,ENNReal.toReal_pow] using h

end HarmonicMeasure.Approximation
