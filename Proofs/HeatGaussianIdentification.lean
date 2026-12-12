module

public import HeatGaussianMeasure
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section


/-! Identification of the literal normalized Gaussian density with Mathlib's
actual standard Gaussian law, used by the pinned Brownian semigroup.
Reuses Mathlib's actual product Gaussian construction and Haar coordinate
map; this is a measure equality, not just a normalization convention. -/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open HarmonicMeasure.Reduction
open scoped Topology ENNReal NNReal

namespace HarmonicMeasure.Heat

theorem map_withDensity_comp_of_measurePreserving
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y}
    (hf : MeasurePreserving f μ ν) {w : Y → ℝ≥0∞} (hw : Measurable w) :
    Measure.map f (μ.withDensity (fun x => w (f x))) = ν.withDensity w := by
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply hf.measurable hA,
    withDensity_apply _ (hf.measurable hA), withDensity_apply _ hA]
  exact (hf.restrict_preimage hA).lintegral_comp hw

theorem density1_half_eq_gaussianPDFReal (z : ℝ) :
    density1 (1 / 2) z = gaussianPDFReal 0 1 z := by
  have hp : (4 * Real.pi * (1 / 2)) ^ (-(1 : ℝ) / 2) = (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [show 4 * Real.pi * (1 / 2) = 2 * Real.pi by ring, Real.sqrt_eq_rpow]
    rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by positivity)]
  unfold density1 gaussianPDFReal
  rw [hp]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  congr 2
  norm_num

theorem pi_standardGaussians_eq_withDensity (d : ℕ) :
    Measure.pi (fun _ : Fin d => gaussianReal 0 1) =
      (volume : Measure (Fin d → ℝ)).withDensity
        (fun x => ENNReal.ofReal (∏ i : Fin d, density1 (1 / 2) (x i))) := by
  let f : ℝ → ℝ := density1 (1 / 2)
  have hfi : Integrable f := density1_integrable (by norm_num)
  have hf0 (x : ℝ) : 0 ≤ f x := by dsimp [f, density1]; positivity
  have hGauss : gaussianReal 0 1 = volume.withDensity (fun z => ENNReal.ofReal (f z)) := by
    rw [gaussianReal_of_var_ne_zero _ (by norm_num : (1 : ℝ≥0) ≠ 0)]
    congr 1
    funext z
    simp only [gaussianPDF, f, density1_half_eq_gaussianPDFReal]
  apply Measure.pi_eq
  intro S hS
  rw [withDensity_apply _ (MeasurableSet.univ_pi hS)]
  have hprod : Integrable (fun x : Fin d → ℝ => ∏ i : Fin d, f (x i)) :=
    Integrable.fintype_prod (fun _ => hfi)
  rw [←ofReal_integral_eq_lintegral_ofReal hprod.integrableOn
    (ae_of_all _ fun x => Finset.prod_nonneg (fun i _ => hf0 (x i)))]
  change ENNReal.ofReal (∫ x, (∏ i : Fin d, f (x i))
    ∂((Measure.pi (fun _ : Fin d => (volume : Measure ℝ))).restrict (univ.pi S))) = _
  rw [Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (fun z => hf0 z))]
  apply Finset.prod_congr rfl
  intro i _
  rw [hGauss, withDensity_apply _ (hS i)]
  exact ofReal_integral_eq_lintegral_ofReal hfi.integrableOn (ae_of_all _ hf0)

theorem standardGaussian_eq_stdGaussian (d : ℕ) :
    standardGaussian d = ProbabilityTheory.stdGaussian (Ambient d) := by
  symm
  have hmap : Measure.map (coordEquiv d) (Measure.pi (fun _ : Fin d => gaussianReal 0 1)) =
      ProbabilityTheory.stdGaussian (Ambient d) :=
    ProbabilityTheory.map_pi_eq_stdGaussian (ι := Fin d)
  rw [←hmap, pi_standardGaussians_eq_withDensity]
  have he : (fun x : Fin d → ℝ => ENNReal.ofReal (∏ i : Fin d, density1 (1 / 2) (x i))) =
      (fun x => ENNReal.ofReal (kernel d (1 / 2) (coordEquiv d x))) := by
    funext x
    rw [kernel_eq_coordinate_product d (by norm_num)]
  rw [he]
  change Measure.map (coordEquiv d)
    (volume.withDensity (fun x => ENNReal.ofReal (kernel d (1 / 2) (coordEquiv d x)))) =
      volume.withDensity (fun x : Ambient d => ENNReal.ofReal (kernel d (1 / 2) x))
  exact map_withDensity_comp_of_measurePreserving
    (w := fun x : Ambient d => ENNReal.ofReal (kernel d (1 / 2) x))
    (coordEquiv_measurePreserving d)
    (kernel_contDiff d (1 / 2)).continuous.measurable.ennreal_ofReal


end HarmonicMeasure.Heat
