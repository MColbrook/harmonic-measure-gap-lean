module

public import HeatGaussianIdentification
public import HeatBoundedDifferentiation
public import MarkovProcess.Examples.HeatSemigroupEuclidean

@[expose] public section


/-! Literal transition-density identification for the actual pinned Brownian
semigroup. Its covariance is t*id, so the heat kernel is exactly K_(t/2).
No transition-density or generator property is supplied as a defining field. -/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open HarmonicMeasure.Reduction
open scoped Topology ENNReal NNReal ZeroAtInfty

namespace HarmonicMeasure.Heat

theorem lintegral_heatMeasure_eq_kernel (d : ℕ) {t : ℝ≥0} (ht : 0 < t)
    (x : Ambient d) {F : Ambient d → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y, F y ∂MarkovProcess.heatMeasure x t) =
      ∫⁻ y, ENNReal.ofReal (kernel d ((t : ℝ) / 2) (x - y)) * F y := by
  have ht0 : (0 : ℝ) < t := NNReal.coe_pos.mpr ht
  let r : ℝ := Real.sqrt ((t : ℝ) / 2)
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos ht0 (by norm_num))
  have hr2 : r ^ 2 = (t : ℝ) / 2 := Real.sq_sqrt (by positivity)
  have hscale : Real.sqrt 2 * r = Real.sqrt (t : ℝ) := by
    dsimp [r]
    rw [←Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  rw [MarkovProcess.heatMeasure, lintegral_map hF (by fun_prop)]
  have hShift : Measurable (fun w : Ambient d => x + w) := by fun_prop
  have hrescale := lintegral_kernel_mark_rescale d hr
    (F := fun w : Ambient d => F (x + w)) (hF.comp hShift)
  rw [hr2, hscale, standardGaussian_eq_stdGaussian] at hrescale
  calc
    _ = ∫⁻ w, ENNReal.ofReal (kernel d ((t : ℝ) / 2) w) * F (x + w) := hrescale.symm
    _ = _ := by
      have hshift := lintegral_add_right_eq_self (μ := (volume : Measure (Ambient d)))
        (fun y => ENNReal.ofReal (kernel d ((t : ℝ) / 2) (x - y)) * F y) x
      rw [←hshift]
      apply lintegral_congr
      intro w
      have he : x - (w + x) = -w := by abel
      change ENNReal.ofReal (kernel d ((t : ℝ) / 2) w) * F (x + w) =
        ENNReal.ofReal (kernel d ((t : ℝ) / 2) (x - (w + x))) * F (w + x)
      rw [he]
      simp only [kernel, norm_neg, add_comm]

theorem heatMeasure_eq_withDensity_kernel (d : ℕ) {t : ℝ≥0} (ht : 0 < t)
    (x : Ambient d) :
    MarkovProcess.heatMeasure x t = volume.withDensity
      (fun y => ENNReal.ofReal (kernel d ((t : ℝ) / 2) (x - y))) := by
  apply Measure.ext_of_lintegral
  intro F hF
  have hK : Measurable (fun y : Ambient d => ENNReal.ofReal (kernel d ((t : ℝ) / 2) (x - y))) := by
    unfold kernel
    fun_prop
  rw [lintegral_heatMeasure_eq_kernel d ht x hF]
  exact (lintegral_withDensity_eq_lintegral_mul volume hK hF).symm

theorem integral_heatMeasure_eq_realHeat (d : ℕ) {t : ℝ≥0} (ht : 0 < t)
    (x : Ambient d) (F : Ambient d → ℝ) :
    (∫ y, F y ∂MarkovProcess.heatMeasure x t) = realHeat d ((t : ℝ) / 2) F x := by
  have hK : Measurable (fun y : Ambient d => ENNReal.ofReal (kernel d ((t : ℝ) / 2) (x - y))) := by
    unfold kernel
    fun_prop
  rw [heatMeasure_eq_withDensity_kernel d ht x,
    integral_withDensity_eq_integral_toReal_smul hK (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have ht0 : (0 : ℝ) < (t : ℝ) / 2 := div_pos (NNReal.coe_pos.mpr ht) (by norm_num)
  simp only [ENNReal.toReal_ofReal (kernel_pos d ht0 _).le, smul_eq_mul, realHeat]

abbrev brownianC0Semigroup (d : ℕ) :
    MarkovProcess.Semigroup.StronglyContinuousContractionSemigroup C₀(Ambient d, ℝ) :=
  (MarkovProcess.isFellerKernelSemigroupE (E := Ambient d)).c0Semigroup

theorem brownianC0Semigroup_apply_pos (d : ℕ) {t : ℝ≥0} (ht : 0 < t)
    (f : C₀(Ambient d, ℝ)) (x : Ambient d) :
    brownianC0Semigroup d t f x = realHeat d ((t : ℝ) / 2) f x := by
  change (∫ y, f y ∂(MarkovProcess.heatSemigroupE t x)) = _
  rw [MarkovProcess.heatSemigroupE_apply]
  exact integral_heatMeasure_eq_realHeat d ht x f


end HarmonicMeasure.Heat
