module

public import NewtonianPotentialBall
public import ExpandingBallAverage
public import Mathlib.Tactic.FieldSimp

@[expose] public section


/-!
# Actual Newtonian potential averages vanish at infinity

The previously proved quadratic integral bound is divided by the exact
Euclidean ball volume. In dimensions at least three this gives an actual
constant times inverse radius. Only the Lebesgue representative of the
extended-valued potential is used; no pointwise identification at atoms is
made. These estimates supply the decay input of L1 Liouville uniqueness.
-/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology

namespace HarmonicMeasure.Potential

theorem quadratic_over_dimension_le (d : ℕ) (hd : 3 ≤ d)
    {R M : ℝ} (hR : 1 ≤ R) (hM : 0 ≤ M) :
    (R + M) ^ 2 / R ^ d ≤ (1 + M) ^ 2 / R := by
  have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hsum : R + M ≤ R * (1 + M) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hR) hM]
  have hsquare : (R + M) ^ 2 ≤ (R * (1 + M)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsum 2
  have hden : R ^ 3 ≤ R ^ d := pow_le_pow_right₀ hR hd
  calc
    (R + M) ^ 2 / R ^ d ≤ (R * (1 + M)) ^ 2 / R ^ d :=
      div_le_div_of_nonneg_right hsquare (pow_nonneg hRp.le _)
    _ ≤ (R * (1 + M)) ^ 2 / R ^ 3 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hRp _) hden
    _ = (1 + M) ^ 2 / R := by field_simp

/-- Compactness and the actual source mass give one finite, nonnegative
constant for the normalized first moments of the true Newtonian potential. -/
theorem exists_native_average_newtonianPotential_inv_radius_bound
    (d : ℕ) (hd : 3 ≤ d) (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    (K : Set (Euclidean d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ R : ℝ, 1 ≤ R →
      PDE.integralAverage (PDE.euclideanBall (0 : PDE.Vec d) R)
        (fun x => ‖(newtonianPotential d μ (PDE.Internal.toHilbert x)).toReal‖) ≤ D / R := by
  obtain ⟨M, hM, hbound⟩ :=
    exists_quadratic_ball_bound_newtonianPotential_of_compact_source d hd μ K hK hμ
  let c : ℝ := (volume (PDE.euclideanBall (0 : PDE.Vec d) 1)).toReal
  have hc : 0 < c := PDE.volume_euclideanBall_toReal_pos 0 (by norm_num)
  let A : ℝ := (μ univ).toReal * newtonianUnitBallIntegral d / c
  have hA : 0 ≤ A := by
    exact div_nonneg (mul_nonneg ENNReal.toReal_nonneg (newtonianUnitBallIntegral_nonneg d)) hc.le
  refine ⟨A * (1 + M) ^ 2, mul_nonneg hA (sq_nonneg _), ?_⟩
  intro R hR
  have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hpre := PDE.Internal.preimage_ball_toHilbert (0 : PDE.Vec d) hRp
  have hvol : volume (PDE.euclideanBall (0 : PDE.Vec d) R) =
      volume (ball (0 : Euclidean d) R) := by
    rw [← hpre]
    simpa only [map_zero] using
      PDE.Internal.measurePreserving_toHilbert.measure_preimage measurableSet_ball.nullMeasurableSet
  have hvolume : (volume (ball (0 : Euclidean d) R)).toReal = R ^ d * c := by
    rw [← hvol, PDE.volume_euclideanBall_toReal_eq_unit_mul_of_pos 0 hRp]
  have hi := hbound (0 : Euclidean d) R hRp
  simp only [norm_zero, add_zero] at hi
  have hAvg : PDE.integralAverage (PDE.euclideanBall (0 : PDE.Vec d) R)
        (fun x => ‖(newtonianPotential d μ (PDE.Internal.toHilbert x)).toReal‖) =
      (R ^ d * c)⁻¹ * ∫ x in ball (0 : Euclidean d) R, ‖(newtonianPotential d μ x).toReal‖ := by
    rw [native_integralAverage_eq_hilbert _ _ hRp]
    simp only [map_zero, ContinuousLinearEquiv.apply_symm_apply, hvolume]
  rw [hAvg]
  have hmult : (R ^ d * c)⁻¹ *
      ((μ univ).toReal * (R + M) ^ 2 * newtonianUnitBallIntegral d) =
        A * ((R + M) ^ 2 / R ^ d) := by
    dsimp [A]
    field_simp
  calc
    (R ^ d * c)⁻¹ * (∫ x in ball (0 : Euclidean d) R, ‖(newtonianPotential d μ x).toReal‖) ≤
        (R ^ d * c)⁻¹ * ((μ univ).toReal * (R + M) ^ 2 * newtonianUnitBallIntegral d) :=
      mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr (mul_nonneg (pow_nonneg hRp.le _) hc.le))
    _ = A * ((R + M) ^ 2 / R ^ d) := hmult
    _ ≤ A * ((1 + M) ^ 2 / R) :=
      mul_le_mul_of_nonneg_left (quadratic_over_dimension_le d hd hR hM.le) hA
    _ = A * (1 + M) ^ 2 / R := by ring

theorem native_average_newtonianPotential_nat_tendsto_zero
    (d : ℕ) (hd : 3 ≤ d) (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    (K : Set (Euclidean d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0) :
    Tendsto (fun n : ℕ =>
      PDE.integralAverage (PDE.euclideanBall (0 : PDE.Vec d) ((n : ℝ) + 1))
        (fun x => ‖(newtonianPotential d μ (PDE.Internal.toHilbert x)).toReal‖))
      atTop (𝓝 0) := by
  obtain ⟨D, hD, hbound⟩ :=
    exists_native_average_newtonianPotential_inv_radius_bound d hd μ K hK hμ
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => D / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_const_nhds (x := D)).mul (tendsto_inv_atTop_zero.comp hn)
  apply squeeze_zero (fun n => ?_) (fun n => hbound _ (by linarith [Nat.cast_nonneg (α := ℝ) n])) hlim
  exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg (fun _ => norm_nonneg _))

theorem native_average_newtonianPotential_double_nat_tendsto_zero
    (d : ℕ) (hd : 3 ≤ d) (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    (K : Set (Euclidean d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0) :
    Tendsto (fun n : ℕ =>
      PDE.integralAverage (PDE.euclideanBall (0 : PDE.Vec d) (2 * ((n : ℝ) + 1)))
        (fun x => ‖(newtonianPotential d μ (PDE.Internal.toHilbert x)).toReal‖))
      atTop (𝓝 0) := by
  have hindex : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    omega
  have h := (native_average_newtonianPotential_nat_tendsto_zero d hd μ K hK hμ).comp hindex
  change Tendsto (fun n : ℕ =>
    PDE.integralAverage (PDE.euclideanBall (0 : PDE.Vec d) (((2 * n + 1 : ℕ) : ℝ) + 1))
      (fun x => ‖(newtonianPotential d μ (PDE.Internal.toHilbert x)).toReal‖))
        atTop (𝓝 0) at h
  have he (n : ℕ) : (((2 * n + 1 : ℕ) : ℝ) + 1) = 2 * ((n : ℝ) + 1) := by push_cast; ring
  simpa only [he] using h

end HarmonicMeasure.Potential

