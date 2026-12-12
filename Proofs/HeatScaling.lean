module

public import HeatOperator
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section


/-! Exact actual Gaussian scaling and a bounded-data approximate identity.
The change of variables uses Mathlib's Haar integral scaling theorem.
The limit is dominated convergence against the fixed, integrable kernel K₁;
no compact-support assumption is made about a Gaussian. -/

noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.Reduction
open scoped Topology ENNReal

namespace HarmonicMeasure.Heat

theorem kernel_square_scale (d : ℕ) {a : ℝ} (ha : 0 < a) (z : Ambient d) :
    kernel d (a ^ 2) (a • z) = (a ^ d)⁻¹ * kernel d 1 z := by
  have hp : (a ^ 2) ^ (-(d : ℝ) / 2) = (a ^ d)⁻¹ := by
    rw [←Real.rpow_natCast_mul ha.le 2 (-(d : ℝ) / 2)]
    norm_num only [Nat.cast_ofNat]
    have he : (2 : ℝ) * (-(d : ℝ) / 2) = -(d : ℝ) := by ring
    rw [he, Real.rpow_neg ha.le, Real.rpow_natCast]
  have he : -‖a • z‖ ^ 2 / (4 * a ^ 2) = -‖z‖ ^ 2 / 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_pow]
    field_simp
  unfold kernel
  rw [Real.mul_rpow (by positivity : 0 ≤ 4 * Real.pi) (sq_nonneg a), hp, he]
  simp only [mul_one]
  ring

theorem integral_kernel_square_scale (d : ℕ) {a : ℝ} (ha : 0 < a)
    (H : Ambient d → ℝ) :
    (∫ y, kernel d (a ^ 2) y * H y) =
      ∫ z, kernel d 1 z * H (a • z) := by
  have hs := Measure.integral_comp_smul_of_nonneg
    (volume : Measure (Ambient d)) (fun y => kernel d (a ^ 2) y * H y) a (hR := ha.le)
  have hn : Module.finrank ℝ (Ambient d) = d := by
    simp [Ambient]
  rw [hn] at hs
  simp_rw [kernel_square_scale d ha, mul_assoc] at hs
  rw [integral_const_mul] at hs
  exact (mul_left_cancel₀ (inv_ne_zero (pow_ne_zero d ha.ne')) hs).symm

theorem integral_kernel_mul_bounded_integrable (d : ℕ) {t : ℝ} (ht : 0 < t)
    {H : Ambient d → ℝ} (hm : AEStronglyMeasurable H volume)
    {B : ℝ} (hb : ∀ x, ‖H x‖ ≤ B) :
    Integrable (fun y => kernel d t y * H y) :=
  (kernel_integrable d ht).mul_bdd hm (ae_of_all _ hb)

theorem tendsto_integral_kernel_square_scale (d : ℕ)
    (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (halim : Tendsto a atTop (𝓝 0))
    {H : Ambient d → ℝ} (hm : Measurable H) (hc : ContinuousAt H 0)
    {B : ℝ} (hb : ∀ x, ‖H x‖ ≤ B) :
    Tendsto (fun n => ∫ y, kernel d ((a n) ^ 2) y * H y) atTop (𝓝 (H 0)) := by
  have hlim : Tendsto (fun n => ∫ z, kernel d 1 z * H (a n • z)) atTop
      (𝓝 (∫ z, kernel d 1 z * H 0)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun z => kernel d 1 z * B)
    · apply Eventually.of_forall
      intro n
      have hs : Measurable (fun z : Ambient d => a n • z) :=
        by fun_prop
      exact ((kernel_contDiff d 1).continuous.measurable.mul (hm.comp hs)).aestronglyMeasurable
    · exact Eventually.of_forall fun n => ae_of_all _ fun z => by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (kernel_pos d zero_lt_one z).le]
        exact mul_le_mul_of_nonneg_left (hb _) (kernel_pos d zero_lt_one z).le
    · exact (kernel_integrable d zero_lt_one).mul_const B
    · exact ae_of_all _ fun z =>
        tendsto_const_nhds.mul (hc.tendsto.comp (by simpa using halim.smul_const z))
  have he : (∫ z, kernel d 1 z * H 0) = H 0 := by
    rw [integral_mul_const, kernel_integral d zero_lt_one, one_mul]
  rw [he] at hlim
  exact hlim.congr' (Eventually.of_forall fun n =>
    (integral_kernel_square_scale d (ha n) H).symm)


end HarmonicMeasure.Heat
