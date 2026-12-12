module

public import NewtonianFundamentalBridge
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section


/-!
# Actual quadratic ball-integral growth of the Newtonian fundamental solution

The constant is its genuine, already proved integrable unit-ball integral.
The scaling identity uses Mathlib's kernel-checked Haar change of variables;
no numerical approximation or assumed polar-coordinate formula is needed.
This estimate is intended for the distributional uniqueness/representation
bridge, and does not by itself identify variational and Newtonian capacities.
-/

noncomputable section
open Set Metric MeasureTheory
open scoped Pointwise

namespace HarmonicMeasure.Potential

theorem newtonianFundamental_smul (d : ℕ) {a : ℝ} (ha : 0 < a) (x : Euclidean d) :
    newtonianFundamental d (a • x) = a ^ (2 - (d : ℝ)) * newtonianFundamental d x := by
  unfold newtonianFundamental
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha,
    Real.mul_rpow ha.le (norm_nonneg x)]
  ring

theorem smul_unit_ball (d : ℕ) {a : ℝ} (ha : 0 < a) :
    a • ball (0 : Euclidean d) 1 = ball (0 : Euclidean d) a := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    have h := mem_ball_zero_iff.mp hy
    nlinarith
  · intro hx
    refine ⟨a⁻¹ • x, ?_, ?_⟩
    · rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr ha), ← div_eq_inv_mul]
      exact (div_lt_one ha).2 (mem_ball_zero_iff.mp hx)
    · simp [smul_smul, ha.ne']

/-- Exact degree-two scaling of the genuine ball integral of `Φ`. -/
theorem integral_newtonianFundamental_ball_scale (d : ℕ) {R : ℝ} (hR : 0 < R) :
    (∫ x in ball (0 : Euclidean d) R, newtonianFundamental d x) =
      R ^ 2 * ∫ x in ball (0 : Euclidean d) 1, newtonianFundamental d x := by
  have h := Measure.setIntegral_comp_smul volume (newtonianFundamental d)
    (ball (0 : Euclidean d) 1) hR.ne'
  rw [smul_unit_ball d hR] at h
  simp_rw [newtonianFundamental_smul d hR] at h
  rw [integral_const_mul] at h
  have hdim : Module.finrank ℝ (Euclidean d) = d := by simp [Euclidean]
  rw [hdim, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hR.le d))] at h
  change R ^ (2 - (d : ℝ)) * (∫ x in ball (0 : Euclidean d) 1, newtonianFundamental d x) =
    (R ^ d)⁻¹ * (∫ x in ball (0 : Euclidean d) R, newtonianFundamental d x) at h
  have hp : R ^ d * R ^ (2 - (d : ℝ)) = R ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hR]
    norm_num
  calc
    (∫ x in ball (0 : Euclidean d) R, newtonianFundamental d x) =
        R ^ d * ((R ^ d)⁻¹ * (∫ x in ball (0 : Euclidean d) R, newtonianFundamental d x)) := by
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hR.ne'), one_mul]
    _ = R ^ d * (R ^ (2 - (d : ℝ)) *
        (∫ x in ball (0 : Euclidean d) 1, newtonianFundamental d x)) := by rw [← h]
    _ = R ^ 2 * (∫ x in ball (0 : Euclidean d) 1, newtonianFundamental d x) := by
      rw [← mul_assoc, hp]

/-- The unit-ball constant is an actual integrable kernel integral. -/
theorem integrable_unitBall_newtonianFundamental (d : ℕ) (hd : 3 ≤ d) :
    IntegrableOn (newtonianFundamental d) (ball (0 : Euclidean d) 1) :=
  integrableOn_newtonianFundamental_ball d hd (by norm_num)

end HarmonicMeasure.Potential

