module

public import GeneralYoung
public import HeatRealConvolution
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section


/-! Actual Gaussian L2 membership, everywhere convolution existence, and
vector-valued L2 contraction. Compact support of the Gaussian is not assumed. -/

noncomputable section
open MeasureTheory ContinuousLinearMap
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ENNReal Convolution

namespace HarmonicMeasure.Heat

theorem kernel_memLp_two (d : ℕ) {t : ℝ} (ht : 0 < t) :
    MemLp (kernel d t) 2 volume := by
  apply (memLp_two_iff_integrable_sq (kernel_contDiff d t).continuous.aestronglyMeasurable).mpr
  apply ((kernel_integrable d ht).const_mul ((4 * Real.pi * t) ^ (-(d : ℝ) / 2))).mono'
    ((kernel_contDiff d t).continuous.pow 2).aestronglyMeasurable
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), pow_two]
    exact mul_le_mul_of_nonneg_right (kernel_le_prefactor d ht x) (kernel_pos d ht x).le

theorem kernel_convolutionExists_memLp_two (d : ℕ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : Ambient d → F} (hf : MemLp f 2 volume) {t : ℝ} (ht : 0 < t) :
    ConvolutionExists (kernel d t) f (lsmul ℝ ℝ) volume :=
  ConvolutionExists.of_memLp_memLp (lsmul ℝ ℝ) (kernel_memLp_two d ht) hf

theorem eLpNorm_heat_convolution_le (d : ℕ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : Ambient d → F} (hf : MemLp f 2 volume) {t : ℝ} (ht : 0 < t) :
    eLpNorm (kernel d t ⋆[lsmul ℝ ℝ, volume] f) 2 volume ≤ eLpNorm f 2 volume :=
  eLpNorm_convolution_le_of_integrable_unit (by norm_num) (by norm_num)
    (kernel_integrable d ht) (fun x => (kernel_pos d ht x).le) (kernel_integral d ht) hf

theorem memLp_heat_convolution (d : ℕ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : Ambient d → F} (hf : MemLp f 2 volume) {t : ℝ} (ht : 0 < t) :
    MemLp (kernel d t ⋆[lsmul ℝ ℝ, volume] f) 2 volume :=
  (eLpNorm_heat_convolution_le d hf ht).trans_lt hf.eLpNorm_lt_top


end HarmonicMeasure.Heat
