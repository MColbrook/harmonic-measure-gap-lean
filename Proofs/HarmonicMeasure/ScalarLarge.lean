module

public import HarmonicMeasure.ScalarCore
public import LeanCert.Core.IntervalRat.Taylor

@[expose] public section


/-!
# Analytic reduction of the large-aperture branch

Only two numerical logarithm bounds are needed for the nonnegative half-line
in `p`. LeanCert is explicitly restricted to kernel certificate verification.
Its interval soundness theorems are reused with attribution to the LeanCert
contributors (Apache-2.0), identified in `docs/attribution.md`.
-/

noncomputable section

namespace HarmonicMeasure.Scalar

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def coeffA (g : ℝ) : ℝ := g - tau + slope * target * tau / g
def coeffB (g : ℝ) : ℝ := 2 * g - tau * Real.log g - slope
def coeffC (g : ℝ) : ℝ := 3 * g / 4 + tau * (1 - g) / 4 + g * Real.log g / 2
def coeffD (g : ℝ) : ℝ := g ^ 2 / 8

theorem log_r_upper : Real.log (99 / 1000 : ℝ) ≤ -(231263 / 100000 : ℝ) := by
  let r : ℚ := 99/1000
  have hmem : (r : ℝ) ∈ LeanCert.Core.IntervalRat.singleton r := by
    simp [LeanCert.Core.IntervalRat.mem_def, LeanCert.Core.IntervalRat.singleton]
  have hlog := LeanCert.Core.IntervalRat.mem_logComputable hmem
    (by norm_num [r, LeanCert.Core.IntervalRat.singleton]) 20
  have hb : (LeanCert.Core.IntervalRat.logComputable
      (LeanCert.Core.IntervalRat.singleton r) 20).hi ≤ -(231263/100000 : ℚ) := by
    decide +kernel
  have hc : ((LeanCert.Core.IntervalRat.logComputable
      (LeanCert.Core.IntervalRat.singleton r) 20).hi : ℝ) ≤ -(231263/100000 : ℝ) := by
    simpa only [Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr hb
  simpa only [r, Rat.cast_div, Rat.cast_ofNat] using hlog.2.trans hc

theorem log_r_lower : -(231264 / 100000 : ℝ) ≤ Real.log (99 / 1000 : ℝ) := by
  let r : ℚ := 99/1000
  have hmem : (r : ℝ) ∈ LeanCert.Core.IntervalRat.singleton r := by
    simp [LeanCert.Core.IntervalRat.mem_def, LeanCert.Core.IntervalRat.singleton]
  have hlog := LeanCert.Core.IntervalRat.mem_logComputable hmem
    (by norm_num [r, LeanCert.Core.IntervalRat.singleton]) 20
  have hb : -(231264/100000 : ℚ) ≤ (LeanCert.Core.IntervalRat.logComputable
      (LeanCert.Core.IntervalRat.singleton r) 20).lo := by
    decide +kernel
  have hc : -(231264/100000 : ℝ) ≤ ((LeanCert.Core.IntervalRat.logComputable
      (LeanCert.Core.IntervalRat.singleton r) 20).lo : ℝ) := by
    simpa only [Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr hb
  simpa only [r, Rat.cast_div, Rat.cast_ofNat] using hc.trans hlog.1

theorem coeffA_lower (g : ℝ) (hg : 0 < g) : (1 / 3125 : ℝ) ≤ coeffA g := by
  have he : coeffA g = (g ^ 2 - tau * g + slope * target * tau) / g := by
    unfold coeffA
    field_simp [ne_of_gt hg]
    <;> ring
  rw [he]
  apply (le_div_iff₀ hg).mpr
  unfold tau slope target
  nlinarith [sq_nonneg (g - (2479 / 25000 : ℝ))]

theorem coeffB_lower (g : ℝ) (hg : 0 < g) : -(21 / 10000 : ℝ) ≤ coeffB g := by
  have hr : (0 : ℝ) < 99 / 1000 := by norm_num
  have ht := Real.log_le_sub_one_of_pos (div_pos hg hr)
  rw [Real.log_div (ne_of_gt hg) (ne_of_gt hr)] at ht
  have hpt := log_r_upper
  unfold coeffB tau slope
  norm_num at ht
  nlinarith

theorem coeffC_lower (g : ℝ) (hg : (99 / 1000 : ℝ) ≤ g) :
    (43 / 10000 : ℝ) ≤ coeffC g := by
  have hr : (0 : ℝ) < 99 / 1000 := by norm_num
  have hg0 : 0 < g := lt_of_lt_of_le hr hg
  have ht := Real.log_le_sub_one_of_pos (div_pos hr hg0)
  rw [Real.log_div (ne_of_gt hr) (ne_of_gt hg0)] at ht
  have hm := mul_le_mul_of_nonneg_left ht hg0.le
  have he : g * ((99 / 1000 : ℝ) / g - 1) = 99 / 1000 - g := by
    field_simp [ne_of_gt hg0]
    <;> ring
  rw [he] at hm
  have hl := mul_le_mul_of_nonneg_left log_r_lower hg0.le
  unfold coeffC tau
  nlinarith

theorem coeffD_nonneg (g : ℝ) : 0 ≤ coeffD g := by
  unfold coeffD
  positivity

/-- A uniform margin for the complete unbounded range `p ≥ 0`, without
truncating that range or using native execution. -/
theorem large_nonnegative_margin (g p : ℝ)
    (hg : (99 / 1000 : ℝ) ≤ g) (hp : 0 ≤ p) :
    (1 / 20000 : ℝ) ≤ poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) p := by
  have hg0 : 0 < g := by linarith
  have ha := coeffA_lower g hg0
  have hb := mul_le_mul_of_nonneg_right (coeffB_lower g hg0) hp
  have hc := mul_le_mul_of_nonneg_right (coeffC_lower g hg) (sq_nonneg p)
  have hd := mul_nonneg (coeffD_nonneg g) (pow_nonneg hp 3)
  unfold poly
  nlinarith [sq_nonneg (86 * p - 21)]

theorem cubic_large_formula (t p g : ℝ) (hw : weight t = g)
    (hgt : g * t = tau) (hg : g ≠ 0) :
    cubic t p - slope * (p - target * t) =
      poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) p := by
  have ht : t = tau / g := (eq_div_iff hg).mpr (by nlinarith [hgt])
  rw [cubic_expansion, hw, ht]
  unfold poly coeffA coeffB coeffC coeffD
  field_simp [hg]
  <;> ring


end HarmonicMeasure.Scalar
