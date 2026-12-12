module

public import BrownianConstantPotentialStart

@[expose] public section


/-! Ordinary uniform sphere probabilities with arbitrary centres are actual
translation pushforwards of the independently defined surface probability.
The literal kernel translation formula gives their shell potentials; the
finite surrounding-sphere Brownian formula follows without assuming any
translation-invariance property of Brownian paths.
-/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal

namespace HarmonicMeasure.Potential

def translatedUniformSphereProbability (d : ℕ) (hd : 1 ≤ d) (c : Euclidean d) (R : ℝ) :
    ProbabilityMeasure (Euclidean d) :=
  (uniformSphereProbability d hd R).map (fun z => c+z)

def translatedUniformSphereMeasure (d : ℕ) (hd : 1 ≤ d) (c : Euclidean d) (R : ℝ) :
    Measure (Euclidean d) := (translatedUniformSphereProbability d hd c R : Measure (Euclidean d))

instance translatedUniformSphereMeasure_probability (d : ℕ) (hd : 1 ≤ d) (c : Euclidean d) (R : ℝ) :
    IsProbabilityMeasure (translatedUniformSphereMeasure d hd c R) := inferInstanceAs
      (IsProbabilityMeasure (translatedUniformSphereProbability d hd c R : Measure (Euclidean d)))

theorem translatedUniformSphereMeasure_eq_map (d : ℕ) (hd : 1 ≤ d) (c : Euclidean d) (R : ℝ) :
    translatedUniformSphereMeasure d hd c R =
      Measure.map (fun z => c+z) (uniformSphereMeasure d hd R) := by
  exact ProbabilityMeasure.toMeasure_map (uniformSphereProbability d hd R)

theorem translatedUniformSphereMeasure_carried (d : ℕ) (hd : 1 ≤ d) (c : Euclidean d)
    {R : ℝ} (hR : 0 < R) : translatedUniformSphereMeasure d hd c R (sphere c R)ᶜ = 0 := by
  rw [translatedUniformSphereMeasure_eq_map, Measure.map_apply (by fun_prop)
    isClosed_sphere.measurableSet.compl]
  have he : (fun z : Euclidean d => c+z) ⁻¹' (sphere c R)ᶜ = (sphere (0 : Euclidean d) R)ᶜ := by
    ext z
    simp only [mem_preimage, mem_compl_iff, mem_sphere, dist_eq_norm, add_sub_cancel_left,
      sub_zero]
  rw [he]
  exact uniformSphereMeasure_carried d hd hR

theorem translatedUniformSphere_potential (d : ℕ) (hd : 3 ≤ d) (c : Euclidean d)
    (R : ℝ) (x : Euclidean d) :
    newtonianPotential d (translatedUniformSphereMeasure d (by omega) c R) x =
      newtonianPotential d (uniformSphereMeasure d (by omega) R) (x-c) := by
  have hm : Measurable (fun z : Euclidean d => newtonianKernel d x z) :=
    ((newtonianKernel_continuous d hd).comp
      ((continuous_const : Continuous (fun _ : Euclidean d => x)).prodMk continuous_id)).measurable
  rw [translatedUniformSphereMeasure_eq_map, newtonianPotential, lintegral_map hm (by fun_prop)]
  apply lintegral_congr
  intro z
  rw [newtonianKernel_eq, newtonianKernel_eq]
  congr 3
  abel

theorem translatedUniformSphere_potential_inside (d : ℕ) (hd : 3 ≤ d) (c : Euclidean d)
    {R : ℝ} (hR : 0 < R) (x : Euclidean d) (hx : x ∈ ball c R) :
    newtonianPotential d (translatedUniformSphereMeasure d (by omega) c R) x =
      newtonianSphereLevel d R := by
  rw [translatedUniformSphere_potential d hd c R x]
  apply uniformSphere_potential_inside d hd hR
  simpa only [mem_ball, dist_eq_norm, sub_zero] using hx

theorem translatedUniformSphereMeasure_zero_of_subset_ball (d : ℕ) (hd : 1 ≤ d)
    (c : Euclidean d) {R : ℝ} (hR : 0 < R) (K : Set (Euclidean d)) (hsub : K ⊆ ball c R) :
    translatedUniformSphereMeasure d hd c R K = 0 := by
  apply measure_mono_null (t := (sphere c R)ᶜ) ?_ (translatedUniformSphereMeasure_carried d hd c hR)
  intro y hy hs
  have hn : dist y c = R := mem_sphere.mp hs
  have hl : dist y c < R := mem_ball.mp (hsub hy)
  linarith


end HarmonicMeasure.Potential

namespace HarmonicMeasure.Heat
open HarmonicMeasure.Potential

theorem brownianAveragedExitLaw_translatedUniformSphere_eq_scaled_canonical
    (d : ℕ) (hd : 3 ≤ d) (c : Euclidean d) {R : ℝ} (hR : 0 < R)
    (K : Set (Euclidean d)) (hK : IsCompact K) (hsub : K ⊆ ball c R) :
    brownianAveragedExitLaw d Kᶜ hK.isClosed.isOpen_compl
      (translatedUniformSphereMeasure d (by omega) c R) =
      newtonianSphereLevel d R • canonicalCapacitaryMeasure d hd K hK := by
  exact brownianAveragedExitLaw_eq_of_constant_potential d hd K hK _
    (translatedUniformSphereMeasure_zero_of_subset_ball d (by omega) c hR K hsub)
    (newtonianSphereLevel d R)
    (ENNReal.div_pos (newtonianCoefficient_pos d).ne' (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)).ne'
    (newtonianSphereLevel_ne_top d hd hR)
    (fun y hy => translatedUniformSphere_potential_inside d hd c hR y (hsub hy))

end HarmonicMeasure.Heat
