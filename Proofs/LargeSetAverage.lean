module

public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section


/-!
# Vanishing averages of a genuine global `Lᵖ` function

This elementary truncation estimate avoids any unproved regularity or
pointwise-decay premise.  For `p > 1`, the actual integrable `p`th power of a
rescaling controls the first moment on any finite-measure set.  Its normalized
first moment tends to zero when the measures of those sets tend to infinity.
Only Mathlib's kernel-checked `MemLp.integrable_norm_rpow` and basic integral
and filter theorems are used.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace HarmonicMeasure.Potential

theorem nonneg_le_one_add_rpow {p a : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) :
    a ≤ 1 + a ^ p := by
  by_cases h : a ≤ 1
  · linarith [Real.rpow_nonneg ha p]
  · have hh := Real.self_le_rpow_of_one_le (le_of_not_ge h) hp
    linarith

theorem norm_le_rescaled_power {X : Type*} (u : X → ℝ) {p ε : ℝ}
    (hp : 1 ≤ p) (hε : 0 < ε) (x : X) :
    ‖u x‖ ≤ ε + ε * ‖(ε⁻¹ • u) x‖ ^ p := by
  have h := mul_le_mul_of_nonneg_left
    (nonneg_le_one_add_rpow hp (norm_nonneg ((ε⁻¹ • u) x))) hε.le
  have he : ε * ‖(ε⁻¹ • u) x‖ = ‖u x‖ := by
    simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hε), ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
  rw [he] at h
  linarith only [h]

theorem average_norm_le_rescaled_power_mass {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {p : ℝ} (hp : 1 < p) {u : X → ℝ}
    (hu : MemLp u (ENNReal.ofReal p) μ) {S : Set X}
    (hSpos : 0 < μ S) (hStop : μ S ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    (μ S).toReal⁻¹ * (∫ x in S, ‖u x‖ ∂μ) ≤
      ε + ε * (∫ x, ‖(ε⁻¹ • u) x‖ ^ p ∂μ) * (μ S).toReal⁻¹ := by
  let : IsFiniteMeasure (μ.restrict S) := ⟨by
    simpa only [Measure.restrict_apply_univ] using (lt_top_iff_ne_top.mpr hStop)⟩
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hG : Integrable (fun x => ‖(ε⁻¹ • u) x‖ ^ p) μ := by
    simpa only [ENNReal.toReal_ofReal hp0.le] using
      (hu.const_smul ε⁻¹).integrable_norm_rpow
        (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top
  have hconst : Integrable (fun _ : X => ε) (μ.restrict S) := integrable_const ε
  have hdom := hconst.add (hG.integrableOn.const_mul ε)
  have hpoint (x : X) : ‖u x‖ ≤ ε + ε * ‖(ε⁻¹ • u) x‖ ^ p :=
    norm_le_rescaled_power u hp.le hε x
  have hnorm : Integrable (fun x => ‖u x‖) (μ.restrict S) :=
    hdom.mono' hu.aestronglyMeasurable.norm.restrict
      (Eventually.of_forall (fun x => by simpa only [norm_norm, Pi.add_apply] using hpoint x))
  have hmass : (∫ x in S, ‖(ε⁻¹ • u) x‖ ^ p ∂μ) ≤
      ∫ x, ‖(ε⁻¹ • u) x‖ ^ p ∂μ :=
    integral_mono_measure μ.restrict_le_self
      (Eventually.of_forall (fun x => Real.rpow_nonneg (norm_nonneg _) p)) hG
  have hint : (∫ x in S, ‖u x‖ ∂μ) ≤
      ε * (μ S).toReal + ε * (∫ x, ‖(ε⁻¹ • u) x‖ ^ p ∂μ) := by
    calc
      (∫ x in S, ‖u x‖ ∂μ) ≤ ∫ x in S, ε + ε * ‖(ε⁻¹ • u) x‖ ^ p ∂μ :=
        integral_mono hnorm hdom hpoint
      _ = ε * (μ S).toReal + ε * (∫ x in S, ‖(ε⁻¹ • u) x‖ ^ p ∂μ) := by
        rw [integral_add hconst (hG.integrableOn.const_mul ε), integral_const,
          integral_const_mul, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul]
        ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hmass hε.le)
  have hv : 0 < (μ S).toReal := ENNReal.toReal_pos hSpos.ne' hStop
  have h := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hv.le)
  convert h using 1
  field_simp [hv.ne']

/-- Growing finite sets have vanishing normalized first moment for an actual
global `Lᵖ` function, `p>1`. No pointwise decay hypothesis is introduced. -/
theorem tendsto_average_norm_zero_of_memLp {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {p : ℝ} (hp : 1 < p) {u : X → ℝ}
    (hu : MemLp u (ENNReal.ofReal p) μ) (S : ℕ → Set X)
    (hSpos : ∀ n, 0 < μ (S n)) (hStop : ∀ n, μ (S n) ≠ ∞)
    (hvol : Tendsto (fun n => (μ (S n)).toReal) atTop atTop) :
    Tendsto (fun n => (μ (S n)).toReal⁻¹ * (∫ x in S n, ‖u x‖ ∂μ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  let ε : ℝ := δ / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  let C : ℝ := ∫ x, ‖(ε⁻¹ • u) x‖ ^ p ∂μ
  have hlim : Tendsto (fun n => ε + ε * C * (μ (S n)).toReal⁻¹)
      atTop (𝓝 ε) := by
    have h : Tendsto (fun n => ε + ε * C * (μ (S n)).toReal⁻¹)
        atTop (𝓝 (ε + ε * C * 0)) := tendsto_const_nhds.add
      (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hvol))
    simpa only [mul_zero, add_zero] using h
  have heps : ε < δ := by dsimp [ε]; linarith
  have hsmall := hlim.eventually (isOpen_Iio.mem_nhds heps)
  filter_upwards [hsmall] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg]
  · exact (average_norm_le_rescaled_power_mass μ hp hu (hSpos n) (hStop n) hε).trans_lt hn
  · exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg (fun _ => norm_nonneg _))

end HarmonicMeasure.Potential

