module

public import AnnularNeighbourhoodFloor
public import GaussianBallMass
public import AnnularPositiveHeatCore

@[expose] public section


/-! A genuine uniform positive floor for all0<eta<=1 heat smoothings.
The true zero-time vacancy floor extends to a fixed ball by actual compact
localization; the literal heat kernel has a fixed positive mass on that ball.
Each actual heat integrand is proved integrable using its fixed-word bound. -/
noncomputable section
open Filter Set MeasureTheory Metric
open HarmonicMeasure.SelfSimilar HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology ContDiff
namespace HarmonicMeasure.Annular
open Potential
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

theorem heatConvolution_lower_of_ball (d : ℕ) (f : Ambient d → ℝ)
    (t : ℝ) (ht : 0<t) (x : Ambient d) (r a : ℝ)
    (hNonneg : ∀ y,0≤f y)
    (hi : Integrable (fun z => Heat.kernel d t z*f (x-z)))
    (hBall : ∀ z∈ball (0 : Ambient d) r,a≤f (x-z)) :
    a*(∫ z : Ambient d in ball 0 r,Heat.kernel d t z)≤heatConvolution d f t x := by
  have hiK := Heat.kernel_integrable d ht
  have hLow : (∫ z : Ambient d in ball 0 r,Heat.kernel d t z*a)≤
      ∫ z : Ambient d in ball 0 r,Heat.kernel d t z*f (x-z) := by
    apply integral_mono_ae (hiK.mul_const a).integrableOn hi.integrableOn
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
    exact mul_le_mul_of_nonneg_left (hBall z hz) (Heat.kernel_pos d ht z).le
  have hTotal : (∫ z : Ambient d in ball 0 r,Heat.kernel d t z*f (x-z))≤heatConvolution d f t x :=
    setIntegral_le_integral hi (ae_of_all _ fun z => mul_nonneg (Heat.kernel_pos d ht z).le (hNonneg _))
  rw [integral_mul_const,mul_comm] at hLow
  exact hLow.trans hTotal

variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]
variable (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))

theorem actual_fixed_word_heat_integrand_integrable (hd : 3≤d)
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (w : List I) (t : ℝ) (ht : 0<t) (x : Euclidean d) :
    Integrable (fun z => Heat.kernel d t z*normalizedCylinderVacancy d S ν w (x-z)) := by
  obtain ⟨C,_hC,hCAll⟩ := actual_Uw_fixed_word_global_bound d S hd ν hcap hE w
  have hMeas : Measurable (fun z : Euclidean d => Heat.kernel d t z*normalizedCylinderVacancy d S ν w (x-z)) :=
    (Heat.kernel_contDiff d t).continuous.measurable.mul
      ((normalizedCylinderVacancy_measurable d S ν w).comp (measurable_const.sub measurable_id))
  apply ((Heat.kernel_integrable d ht).const_mul C).mono' hMeas.aestronglyMeasurable
  exact ae_of_all _ fun z => by
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos (Heat.kernel_pos d ht z)]
    exact (mul_le_mul_of_nonneg_left (hCAll _) (Heat.kernel_pos d ht z).le).trans_eq (mul_comm _ _)

theorem actual_annular_uniform_heat_floor_of_core_floor (hd : 3≤d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (a : ℝ) (ha : 0<a)
    (hFloor : ∀ w : List I,ν (symbolicCylinder w)≠0 → ∀ x∈annularCore d S,
      a≤normalizedCylinderVacancy d S ν w x) :
    ∃ b : ℝ,0<b ∧ ∀ w : List I,ν (symbolicCylinder w)≠0 →
      ∀ η : ℝ,0<η → η≤1 → ∀ x∈annularCore d S,b≤normalizedHeatVacancy d S ν w η x := by
  obtain ⟨r,hr,hBall⟩ := actual_annular_neighbourhood_floor_of_core_floor d S hd hHom hB hHalf ν hcap hE a ha hFloor
  obtain ⟨b,hb,hMass⟩ := heat_kernel_ball_uniform_lower d hr
  refine ⟨(a/2)*b,by positivity,?_⟩
  intro w hw η hη hη1 x hx
  change (a/2)*b≤heatConvolution d (normalizedCylinderVacancy d S ν w) η x
  calc
    (a/2)*b≤(a/2)*(∫ z : Euclidean d in ball 0 r,Heat.kernel d η z) :=
      mul_le_mul_of_nonneg_left (hMass η hη hη1) (by positivity)
    _≤heatConvolution d (normalizedCylinderVacancy d S ν w) η x := by
      apply heatConvolution_lower_of_ball d _ η hη x r (a/2)
        (normalizedCylinderVacancy_nonnegative d S hd ν hcap hE w)
        (actual_fixed_word_heat_integrand_integrable d S hd ν hcap hE w η hη x)
      intro z hz
      apply hBall w hw x hx (x-z)
      have he : x-(x-z)=z := by abel
      rw [he]
      simpa only [mem_ball,dist_zero_right] using hz

end HarmonicMeasure.Annular
