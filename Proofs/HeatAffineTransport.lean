module

public import HeatGaussianMarkTransport
public import AnnularPositiveHeatFamily

@[expose] public section


/-! Literal Gaussian heat convolution commutes with positive scalar
homotheties, by a genuine measure pushforward. All source measures are the
actual kernel-density measures, not an assumed Gaussian distribution. -/
noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology ContDiff
namespace HarmonicMeasure.Annular
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

theorem heatMeasure_map_pos_smul (d : ℕ) (a t : ℝ) (ha : 0<a) (ht : 0<t) :
    (volume.withDensity (fun z : Ambient d => ENNReal.ofReal (Heat.kernel d t z))).map (fun z => a • z)=
      volume.withDensity (fun z : Ambient d => ENNReal.ofReal (Heat.kernel d (a^2*t) z)) := by
  apply Measure.ext_of_lintegral _
  intro F hF
  rw [lintegral_map' hF.aemeasurable (measurable_const_smul a).aemeasurable]
  change (∫⁻ z : Ambient d,(F ∘ (fun z => a • z)) z ∂volume.withDensity
    (fun z => ENNReal.ofReal (Heat.kernel d t z)))=_
  rw [lintegral_withDensity_eq_lintegral_mul volume
      (Heat.kernel_contDiff d t).continuous.measurable.ennreal_ofReal (hF.comp (measurable_const_smul a)),
    lintegral_withDensity_eq_lintegral_mul volume
      (Heat.kernel_contDiff d (a^2*t)).continuous.measurable.ennreal_ofReal hF]
  exact (Heat.lintegral_kernel_space_scale d ha ht hF).symm

theorem heatConvolution_eq_density_integral (d : ℕ) (f : Ambient d → ℝ)
    (t : ℝ) (ht : 0<t) (x : Ambient d) :
    heatConvolution d f t x=∫ z : Ambient d,f (x-z) ∂volume.withDensity
      (fun z => ENNReal.ofReal (Heat.kernel d t z)) := by
  rw [integral_withDensity_eq_integral_toReal_smul
    (Heat.kernel_contDiff d t).continuous.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    change Heat.kernel d t z*f (x-z)=(ENNReal.ofReal (Heat.kernel d t z)).toReal • f (x-z)
    rw [ENNReal.toReal_ofReal (Heat.kernel_pos d ht z).le,smul_eq_mul]

theorem heatConvolution_positive_homothety (d : ℕ) (f : Ambient d → ℝ) (hf : Measurable f)
    (c : Ambient d) (R α t : ℝ) (hR : 0<R) (ht : 0<t) (x : Ambient d) :
    heatConvolution d (fun y => α*f (c+R • y)) t x=
      α*heatConvolution d f (R^2*t) (c+R • x) := by
  let μ : Measure (Ambient d) := volume.withDensity (fun z => ENNReal.ofReal (Heat.kernel d t z))
  have hM : AEStronglyMeasurable (fun z : Ambient d => f ((c+R • x)-z)) (μ.map (fun z => R • z)) :=
    (hf.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  calc
    heatConvolution d (fun y => α*f (c+R • y)) t x=
        α*∫ z : Ambient d,f (c+R • (x-z)) ∂μ := by
      rw [heatConvolution_eq_density_integral d _ t ht,integral_const_mul]
    _=α*∫ z : Ambient d,f ((c+R • x)-R • z) ∂μ := by
      congr 1
      apply integral_congr_ae
      exact ae_of_all _ fun z => by
        change f (c+R • (x-z))=f ((c+R • x)-R • z)
        congr 1
        rw [smul_sub]
        abel
    _=α*∫ z : Ambient d,f ((c+R • x)-z) ∂μ.map (fun z => R • z) := by
      rw [integral_map (measurable_const_smul R).aemeasurable hM]
    _=α*∫ z : Ambient d,f ((c+R • x)-z) ∂volume.withDensity
        (fun z => ENNReal.ofReal (Heat.kernel d (R^2*t) z)) := by
      rw [show μ.map (fun z => R • z)=_ from heatMeasure_map_pos_smul d R t hR ht]
    _=α*heatConvolution d f (R^2*t) (c+R • x) := by
      rw [heatConvolution_eq_density_integral d _ (R^2*t) (mul_pos (sq_pos_of_pos hR) ht)]

end HarmonicMeasure.Annular
