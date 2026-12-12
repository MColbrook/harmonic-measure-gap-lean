module

public import LpTranslation
public import HeatLpBasic
public import HeatScaling

@[expose] public section


/-! Actual vector L2 convergence of Gaussian convolutions.
Minkowski bounds the error by the Gaussian average of the actual L2
translation error. Mathlib's Lp translation continuity makes that a bounded
continuous function vanishing at zero; exact Gaussian scaling and dominated
convergence then give the limit. All kernels retain their full support. -/

noncomputable section
open Filter MeasureTheory ContinuousLinearMap
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ENNReal Convolution

namespace HarmonicMeasure.Heat

theorem eLpNorm_heat_sub_le_translation_error (d : ℕ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : Ambient d → F} (hf : MemLp f 2 volume) {t : ℝ} (ht : 0 < t) :
    eLpNorm (fun x => (kernel d t ⋆[lsmul ℝ ℝ, volume] f) x - f x) 2 volume ≤
      ∫⁻ y, ENNReal.ofReal (kernel d t y) *
        eLpNorm (fun x => f (x - y) - f x) 2 volume := by
  let G := fun x y => kernel d t y • (f (x - y) - f x)
  have hk := (kernel_integrable d ht).aestronglyMeasurable
  have hm : AEStronglyMeasurable (Function.uncurry G) (volume.prod volume) := by
    have hc := hk.convolution_integrand (μ := volume) (lsmul ℝ ℝ) hf.aestronglyMeasurable
    have hconst := hk.comp_snd.smul hf.aestronglyMeasurable.comp_fst
    apply (hc.sub hconst).congr
    exact ae_of_all _ fun p => by
      change kernel d t p.2 • f (p.1 - p.2) - kernel d t p.2 • f p.1 =
        kernel d t p.2 • (f (p.1 - p.2) - f p.1)
      rw [smul_sub]
  have hi (x : Ambient d) : (∫ y, G x y) =
      (kernel d t ⋆[lsmul ℝ ℝ, volume] f) x - f x := by
    simp_rw [G, smul_sub]
    have hfi : Integrable (fun y => kernel d t y • f (x - y)) := by
      simpa only [lsmul_apply] using ((kernel_convolutionExists_memLp_two d hf ht) x).integrable
    rw [integral_sub hfi
      ((kernel_integrable d ht).smul_const (f x)), integral_smul_const,
      kernel_integral d ht, one_smul]
    rfl
  have h := eLpNorm_integral_le_lintegral_eLpNorm volume volume
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) G hm
  simp_rw [hi] at h
  have he (y) : eLpNorm (fun x => G x y) 2 volume =
      ENNReal.ofReal (kernel d t y) * eLpNorm (fun x => f (x - y) - f x) 2 volume := by
    rw [show (fun x => G x y) =
      (kernel d t y) • (fun x => f (x - y) - f x) from rfl, eLpNorm_const_smul]
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (kernel_pos d ht y).le]
  simpa only [he] using h

theorem tendsto_eLpNorm_heat_sub (d : ℕ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : Ambient d → F} (hf : MemLp f 2 volume)
    (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (halim : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm
      (fun x => (kernel d ((a n) ^ 2) ⋆[lsmul ℝ ℝ, volume] f) x - f x) 2 volume)
      atTop (𝓝 0) := by
  let g : Lp F 2 (volume : Measure (Ambient d)) := hf.toLp f
  let H : Ambient d → ℝ := fun y => ‖lpTranslate g y - g‖
  have hc : Continuous H := ((continuous_lpTranslate (by norm_num) g).sub continuous_const).norm
  have hb (y : Ambient d) : ‖H y‖ ≤ 2 * ‖g‖ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact norm_lpTranslate_sub_le g y
  have h0 : H 0 = 0 := by simp [H, lpTranslate_zero]
  have hlim := tendsto_integral_kernel_square_scale d a ha halim hc.measurable hc.continuousAt hb
  rw [h0] at hlim
  have hlimE : Tendsto (fun n => ENNReal.ofReal
      (∫ y, kernel d ((a n) ^ 2) y * H y)) atTop (𝓝 (0 : ℝ≥0∞)) := by
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.tendsto 0 |>.comp hlim
  have hbound (n : ℕ) : eLpNorm
      (fun x => (kernel d ((a n) ^ 2) ⋆[lsmul ℝ ℝ, volume] f) x - f x) 2 volume ≤
        ENNReal.ofReal (∫ y, kernel d ((a n) ^ 2) y * H y) := by
    have ht : 0 < (a n) ^ 2 := sq_pos_of_pos (ha n)
    have he : (∫⁻ y, ENNReal.ofReal (kernel d ((a n) ^ 2) y) *
      eLpNorm (fun x => f (x - y) - f x) 2 volume) =
      ENNReal.ofReal (∫ y, kernel d ((a n) ^ 2) y * H y) := by
      have hi := integral_kernel_mul_bounded_integrable d ht hc.aestronglyMeasurable hb
      rw [ofReal_integral_eq_lintegral_ofReal hi
        (ae_of_all _ fun y => mul_nonneg (kernel_pos d ht y).le (norm_nonneg _))]
      apply lintegral_congr
      intro y
      rw [eLpNorm_translation_sub_eq_ofReal_norm hf, ENNReal.ofReal_mul (kernel_pos d ht y).le]
    rw [←he]
    exact eLpNorm_heat_sub_le_translation_error d hf ht
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  filter_upwards [(ENNReal.tendsto_nhds_zero.mp hlimE) ε hε] with n hn
  exact (hbound n).trans hn


end HarmonicMeasure.Heat
