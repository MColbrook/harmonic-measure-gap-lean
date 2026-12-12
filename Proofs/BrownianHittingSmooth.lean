module

public import BrownianHitMeanValue
public import SphericalReproduction
public import RadialMollifier
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

@[expose] public section


/-! The literal Borel hitting probability is smooth inside the exit domain.
Its actual bounded measurable spherical means prove exact radial mollifier
reproduction; the genuine compact convolution theorem then gives smoothness.
No regular harmonic representative is supplied as a defining field.
-/

noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ContDiff Convolution ENNReal

namespace HarmonicMeasure.Heat

def hittingProbability (d : ℕ) (U : Set (Ambient d)) (hU : IsOpen U)
    (A : Set (Ambient d)) (x : Ambient d) : ℝ := (brownianExitLaw d U hU x A).toReal

theorem hittingProbability_measurable (d : ℕ) (U : Set (Ambient d)) (hU : IsOpen U)
    (A : Set (Ambient d)) (hA : MeasurableSet A) : Measurable (hittingProbability d U hU A) := by
  let κ := MarkovProcess.SubMarkovKernelSemigroup.IsConservative.exitLaw
    MarkovProcess.isConservative_heatSemigroupE U hU
  exact (κ.measurable_coe hA).ennreal_toReal

theorem hittingProbability_bounds (d : ℕ) (U : Set (Ambient d)) (hU : IsOpen U)
    (A : Set (Ambient d)) (x : Ambient d) :
    0 ≤ hittingProbability d U hU A x ∧ hittingProbability d U hU A x ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have h : brownianExitLaw d U hU x A ≤ 1 :=
    (measure_mono (subset_univ A)).trans (brownianExitLaw_mass_le_one d U hU x)
  simpa only [hittingProbability, ENNReal.toReal_one] using
    ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤) h

theorem hittingProbability_locallyIntegrable (d : ℕ) (U : Set (Ambient d)) (hU : IsOpen U)
    (A : Set (Ambient d)) (hA : MeasurableSet A) : LocallyIntegrable (hittingProbability d U hU A) := by
  have hm := hittingProbability_measurable d U hU A hA
  apply (memLp_top_of_bound hm.aestronglyMeasurable 1 ?_).locallyIntegrable (by simp)
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hittingProbability_bounds d U hU A x).1]
    exact (hittingProbability_bounds d U hU A x).2

theorem radialMollifier_convolution_hittingProbability_eq (d : ℕ) (hd : 3 ≤ d)
    (U : Set (Ambient d)) (hU : IsOpen U) (A : Set (Ambient d)) (hA : MeasurableSet A)
    (c : Ambient d) {s : ℝ} (hs : 0 < s) (hclosed : closedBall c s ⊆ U) :
    (radialMollifier d s ⋆[lsmul ℝ ℝ, volume] hittingProbability d U hU A) c =
      hittingProbability d U hU A c := by
  let f := hittingProbability d U hU A
  let u : Ambient d → ℝ := fun z => f (c+z)
  let F : ℝ → ℝ := PDE.harmonicKernelScaledProfile d s
  have hfm : Measurable f := hittingProbability_measurable d U hU A hA
  have hum : Measurable u := hfm.comp (by fun_prop : Measurable (fun z : Ambient d => c+z))
  have hF : Continuous F := (PDE.harmonicKernelScaledProfile_smooth d s).continuous
  have hK : (fun z : Ambient d => F (‖z‖^2)) = radialMollifier d s := by
    funext z
    exact (radialMollifier_eq_profile d s z).symm
  have hc : HasCompactSupport (fun z : Ambient d => F (‖z‖^2)) := by
    rw [hK]
    exact radialMollifier_hasCompactSupport d hs
  have hb (z : Ambient d) : ‖u z‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hittingProbability_bounds d U hU A (c+z)).1]
    exact (hittingProbability_bounds d U hU A (c+z)).2
  have havg (r : ℝ) (hr : 0 < r) (hnz : F (r^2) ≠ 0) :
      PDE.Internal.sphereAverage 0 r u = u 0 := by
    have hrs : r < s := by
      apply lt_of_not_ge
      intro hsr
      exact hnz (PDE.harmonicKernelScaledProfile_zero_of_scale_squared_le hs (by nlinarith))
    have hmean := brownianExitLaw_spherical_mean_toReal d hd U hU A hA c hr
      ((closedBall_subset_closedBall hrs.le).trans hclosed)
    change f c = ∫ y, f y ∂translatedUniformSphereMeasure d (by omega) c r at hmean
    rw [integral_translatedUniformSphere_eq_average_of_stronglyMeasurable d (by omega) c r f
      hfm.stronglyMeasurable] at hmean
    simpa only [u, PDE.Internal.sphereAverage, zero_add, add_zero] using hmean.symm
  have hrep := radial_integral_reproduction_of_bounded_measurable_sphere_means
    d (by omega) F hF hc u hum 1 hb havg
  have he : (∫ z, radialMollifier d s z * f (c+z)) = f c := by
    simpa only [F, u, ←radialMollifier_eq_profile, add_zero,
      radialMollifier_integral_one d hs, mul_one] using hrep
  rw [convolution_def]
  change (∫ z, radialMollifier d s z * f (c-z)) = f c
  rw [←integral_neg_eq_self (fun z : Ambient d => radialMollifier d s z * f (c-z)) volume]
  simpa only [radialMollifier_neg, sub_neg_eq_add] using he

theorem hittingProbability_contDiffOn (d : ℕ) (hd : 3 ≤ d)
    (U : Set (Ambient d)) (hU : IsOpen U) (A : Set (Ambient d)) (hA : MeasurableSet A) :
    ContDiffOn ℝ (⊤ : ℕ∞) (hittingProbability d U hU A) U := by
  intro x hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  let s : ℝ := ε/4
  have hs : 0 < s := by dsimp [s]; positivity
  have hlocal (y : Ambient d) (hy : y ∈ ball x s) : closedBall y s ⊆ U := by
    intro z hz
    apply hball
    rw [mem_ball]
    have hy' : dist y x < s := mem_ball.mp hy
    have hz' : dist z y ≤ s := mem_closedBall.mp hz
    have ht := dist_triangle z y x
    dsimp [s] at *
    linarith
  have hg : ContDiff ℝ (⊤ : ℕ∞)
      (radialMollifier d s ⋆[lsmul ℝ ℝ, volume] hittingProbability d U hU A) :=
    (radialMollifier_hasCompactSupport d hs).contDiff_convolution_left
      (L := lsmul ℝ ℝ) (radialMollifier_contDiff d s)
      (hittingProbability_locallyIntegrable d U hU A hA)
  have he : hittingProbability d U hU A =ᶠ[𝓝 x]
      (radialMollifier d s ⋆[lsmul ℝ ℝ, volume] hittingProbability d U hU A) := by
    filter_upwards [ball_mem_nhds x hs] with y hy
    exact (radialMollifier_convolution_hittingProbability_eq d hd U hU A hA y hs (hlocal y hy)).symm
  exact (hg.contDiffAt.congr_of_eventuallyEq he).contDiffWithinAt


end HarmonicMeasure.Heat
