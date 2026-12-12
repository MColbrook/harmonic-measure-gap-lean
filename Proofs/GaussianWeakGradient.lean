module

public import WeakGradientNoncompact
public import HeatLpApproximation
public import HeatBoundedGradient
public import HeatTailSmooth

@[expose] public section


/-! Actual heat regularization commutes with the genuine global L2 weak
gradient of a bounded datum. Noncompact Gaussian tests are justified by
the proved cutoff extension; actual bounded-data Gaussian differentiation
then identifies the classical gradient. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap
open HarmonicMeasure.Reduction HarmonicMeasure.Potential BMCompactPDE
open scoped Topology ContDiff ENNReal Convolution

namespace HarmonicMeasure.Heat

theorem integrable_kernel_gradient_norm_reflected (d : ℕ) {t : ℝ} (ht : 0 < t)
    (x : Ambient d) : Integrable (fun y => ‖gradient (kernel d t) (x - y)‖) := by
  have h := realHeat_derivative_integrable d ht
    (show Measurable (fun _y : Ambient d => (1 : ℝ)) from measurable_const)
    zero_le_one (fun _ => by simp) x
  simpa only [one_smul, kernel_fderiv_norm] using h.norm

theorem gradient_realHeat_eq_convolution_weakGradient (d : ℕ)
    {u : Ambient d → ℝ} {g : Ambient d → Ambient d}
    (hum : Measurable u) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ y, ‖u y‖ ≤ B)
    (hg : MemLp g 2 volume) (hw : HasWeakGradientOn univ u g)
    {t : ℝ} (ht : 0 < t) :
    gradient (realHeat d t u) = kernel d t ⋆[lsmul ℝ ℝ, volume] g := by
  funext x
  apply PiLp.ext
  intro i
  let φ : Ambient d → ℝ := fun y => kernel d t (x - y)
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ :=
    (kernel_contDiff d t).comp (contDiff_const.sub contDiff_id)
  have hφi : Integrable φ := kernel_reflected_integrable d ht x
  have hφm : MemLp φ 2 volume :=
    (kernel_memLp_two d ht).comp_measurePreserving (volume.measurePreserving_sub_left x)
  have hφgrad (y : Ambient d) : gradient φ y = -gradient (kernel d t) (x - y) :=
    gradient_comp_const_sub_actual ((kernel_contDiff d t).differentiable (by simp)) x y
  have hφgi : Integrable (fun y => ‖gradient φ y‖) := by
    simp_rw [hφgrad, norm_neg]
    exact integrable_kernel_gradient_norm_reflected d ht x
  have he := (integral_weakGradient_noncompact hum hB0 hB hg hw hφ hφi hφm hφgi i).2.2
  change (∫ y, u y * gradient φ y i) = -(∫ y, g y i * kernel d t (x - y)) at he
  simp_rw [hφgrad, PiLp.neg_apply, mul_neg, integral_neg] at he
  have he' := neg_injective he
  rw [gradient_coordinate_eq_fderiv_basis,
    (realHeat_hasFDerivAt d ht hum hB0 hB x).fderiv,
    ContinuousLinearMap.integral_apply (realHeat_derivative_integrable d ht hum hB0 hB x)]
  simp only [smul_apply, smul_eq_mul]
  simp_rw [←gradient_coordinate_eq_fderiv_basis (kernel d t)]
  rw [he', convolution, eval_integral_piLp]
  · change (∫ y, g y i * kernel d t (x - y)) = ∫ y, kernel d t y * g (x - y) i
    have hswap := convolution_lsmul_swap (f := kernel d t) (g := fun y => g y i)
      (μ := volume) (x := x)
    simpa only [convolution, lsmul_apply, smul_eq_mul, mul_comm] using hswap.symm
  · intro j
    exact ((ConvolutionExists.of_memLp_memLp (lsmul ℝ ℝ)
      (kernel_memLp_two d ht) (memLp_coordinate hg j)) x).integrable

theorem gradient_regularizedPotential_eq_heat_weakGradient (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (hU : ∀ x, HarmonicMeasure.Potential.newtonianPotential d μ x ≤ 1)
    {g : Ambient d → Ambient d} (hg : MemLp g 2 volume)
    (hw : HasWeakGradientOn univ
      (fun x => (HarmonicMeasure.Potential.newtonianPotential d μ x).toReal) g)
    {t : ℝ} (ht : 0 < t) :
    gradient (fun x => (regularizedPotential d μ t x).toReal) =
      kernel d t ⋆[lsmul ℝ ℝ, volume] g := by
  have he : (fun x => (regularizedPotential d μ t x).toReal) =
      realHeat d t (fun x => (HarmonicMeasure.Potential.newtonianPotential d μ x).toReal) :=
    funext (regularizedPotential_toReal_eq_integral d hd μ hU ht)
  rw [he]
  apply gradient_realHeat_eq_convolution_weakGradient d
    (newtonianPotential_measurable d μ).ennreal_toReal (B := 1) zero_le_one ?_ hg hw ht
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤) (hU x)

theorem memLp_gradient_regularizedPotential (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (hU : ∀ x, HarmonicMeasure.Potential.newtonianPotential d μ x ≤ 1)
    {g : Ambient d → Ambient d} (hg : MemLp g 2 volume)
    (hw : HasWeakGradientOn univ
      (fun x => (HarmonicMeasure.Potential.newtonianPotential d μ x).toReal) g)
    {t : ℝ} (ht : 0 < t) :
    MemLp (gradient (fun x => (regularizedPotential d μ t x).toReal)) 2 volume := by
  rw [gradient_regularizedPotential_eq_heat_weakGradient d hd μ hU hg hw ht]
  exact memLp_heat_convolution d hg ht

theorem tendsto_eLpNorm_gradient_regularizedPotential_sub (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (hU : ∀ x, HarmonicMeasure.Potential.newtonianPotential d μ x ≤ 1)
    {g : Ambient d → Ambient d} (hg : MemLp g 2 volume)
    (hw : HasWeakGradientOn univ
      (fun x => (HarmonicMeasure.Potential.newtonianPotential d μ x).toReal) g)
    (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (halim : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm
      (fun x => gradient (fun y => (regularizedPotential d μ ((a n) ^ 2) y).toReal) x - g x)
      2 volume) atTop (𝓝 0) := by
  simp_rw [gradient_regularizedPotential_eq_heat_weakGradient d hd μ hU hg hw (sq_pos_of_pos (ha _))]
  exact tendsto_eLpNorm_heat_sub d hg a ha halim


end HarmonicMeasure.Heat
