module

public import FinitePotentialPointwise
public import NewtonianCompactPotential

@[expose] public section


/-!
# Actual far-field bounds of a compact Newtonian source

The triangle inequality and the genuine compact source radius give a lower
bound for every sampled source distance. Integrating the actual normalized
ENNReal kernel yields the exact mass/coefficient/radius bound. The real
estimate is taken only after finiteness of that true bound is established.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace HarmonicMeasure.Potential

theorem newtonianPotential_le_farField (d : ℕ) (μ : Measure (Euclidean d))
    {M : ℝ} (_hM : 0 < M) (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ M)
    {x : Euclidean d} (hx : 2 * M ≤ ‖x‖) :
    newtonianPotential d μ x ≤
      newtonianCoefficient d * μ univ / (ENNReal.ofReal (‖x‖ / 2)) ^ (d - 2) := by
  have hkernel : ∀ᵐ y ∂μ, newtonianKernel d x y ≤
      newtonianCoefficient d / (ENNReal.ofReal (‖x‖ / 2)) ^ (d - 2) := by
    filter_upwards [hμ] with y hy
    have htriangle : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x - y) y
    have hlower : ‖x‖ / 2 ≤ ‖x - y‖ := by linarith
    rw [newtonianKernel_eq, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' le_rfl (ENNReal.inv_le_inv.mpr
      (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hlower) (d - 2)))
  calc
    newtonianPotential d μ x ≤
        ∫⁻ _y, newtonianCoefficient d / (ENNReal.ofReal (‖x‖ / 2)) ^ (d - 2) ∂μ :=
      lintegral_mono_ae hkernel
    _ = newtonianCoefficient d * μ univ / (ENNReal.ofReal (‖x‖ / 2)) ^ (d - 2) := by
      rw [lintegral_const]
      simp only [div_eq_mul_inv]
      ac_rfl

theorem newtonianFarField_bound_ne_top (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    {M : ℝ} (hM : 0 < M) {x : Euclidean d} (hx : 2 * M ≤ ‖x‖) :
    newtonianCoefficient d * μ univ / (ENNReal.ofReal (‖x‖ / 2)) ^ (d - 2) ≠ ∞ := by
  have hnorm : 0 < ‖x‖ / 2 := by linarith
  rw [div_eq_mul_inv]
  apply ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (newtonianCoefficient_ne_top d hd) (measure_ne_top μ univ))
  apply ENNReal.inv_ne_top.mpr
  exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr hnorm).ne'

theorem newtonianPotential_toReal_le_farField (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    {M : ℝ} (hM : 0 < M) (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ M)
    {x : Euclidean d} (hx : 2 * M ≤ ‖x‖) :
    (newtonianPotential d μ x).toReal ≤
      (newtonianCoefficient d).toReal * (μ univ).toReal / (‖x‖ / 2) ^ (d - 2) := by
  have h := ENNReal.toReal_mono (newtonianFarField_bound_ne_top d hd μ hM hx)
    (newtonianPotential_le_farField d μ hM hμ hx)
  have hnorm : 0 ≤ ‖x‖ / 2 := by positivity
  simpa only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hnorm] using h

/-- Compactness supplies the actual radius, and the coefficient uses the
paper's exact c_d and the actual total source mass. -/
theorem exists_newtonianPotential_farField_bound_of_compact_source
    (d : ℕ) (hd : 3 ≤ d) (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    (K : Set (Euclidean d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : Euclidean d, 2 * M ≤ ‖x‖ →
      (newtonianPotential d μ x).toReal ≤
        ((newtonianCoefficient d).toReal * (μ univ).toReal * (2 : ℝ) ^ (d - 2)) /
          ‖x‖ ^ (d - 2) := by
  obtain ⟨M, hM, hsource⟩ := exists_ae_norm_bound_of_compact_source d μ K hK hμ
  refine ⟨M, hM, ?_⟩
  intro x hx
  have h := newtonianPotential_toReal_le_farField d hd μ hM hsource hx
  have he : (newtonianCoefficient d).toReal * (μ univ).toReal / (‖x‖ / 2) ^ (d - 2) =
      ((newtonianCoefficient d).toReal * (μ univ).toReal * (2 : ℝ) ^ (d - 2)) /
        ‖x‖ ^ (d - 2) := by
    rw [div_pow, div_div_eq_mul_div]
  rwa [he] at h

end HarmonicMeasure.Potential

