module

public import BrownianHittingSmooth
public import SphericalMeanHarmonic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

@[expose] public section


/-! Classical harmonicity of the literal actual Borel hitting probability.
Smooth radial reproduction and the proved converse spherical mean-value
theorem give its actual pointwise Laplacian. This works on each component
of the genuine open exit domain and assumes no harmonic representative.
-/

noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap InnerProductSpace
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ContDiff Convolution ENNReal Laplacian

namespace HarmonicMeasure.Heat

theorem hittingProbability_laplacian_eq_zero (d : ℕ) (hd : 3 ≤ d)
    (U : Set (Ambient d)) (hU : IsOpen U) (A : Set (Ambient d)) (hA : MeasurableSet A)
    (x : Ambient d) (hx : x ∈ U) : Δ (hittingProbability d U hU A) x = 0 := by
  let f := hittingProbability d U hU A
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  let s : ℝ := ε/4
  have hs : 0 < s := by dsimp [s]; positivity
  have hsε : s < ε := by dsimp [s]; linarith
  have hlocal (y : Ambient d) (hy : y ∈ ball x s) : closedBall y s ⊆ U := by
    intro z hz
    apply hball
    rw [mem_ball]
    have hy' : dist y x < s := mem_ball.mp hy
    have hz' : dist z y ≤ s := mem_closedBall.mp hz
    have ht := dist_triangle z y x
    dsimp [s] at *
    linarith
  let g := radialMollifier d s ⋆[lsmul ℝ ℝ, volume] f
  have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
    (radialMollifier_hasCompactSupport d hs).contDiff_convolution_left
      (L := lsmul ℝ ℝ) (radialMollifier_contDiff d s)
      (hittingProbability_locallyIntegrable d U hU A hA)
  have hloc (y : Ambient d) (hy : y ∈ ball x s) : g y = f y :=
    radialMollifier_convolution_hittingProbability_eq d hd U hU A hA y hs (hlocal y hy)
  have he : f =ᶠ[𝓝 x] g := by
    filter_upwards [ball_mem_nhds x hs] with y hy
    exact (hloc y hy).symm
  have hm : Measurable f := hittingProbability_measurable d U hU A hA
  have hmean (r : ℝ) (hr : 0 < r) (hrs : r < s) : PDE.Internal.sphereAverage x r g = g x := by
    have hclosed : closedBall x r ⊆ U := (closedBall_subset_ball (hrs.trans hsε)).trans hball
    have hmf := brownianExitLaw_spherical_mean_toReal d hd U hU A hA x hr hclosed
    change f x = ∫ y, f y ∂translatedUniformSphereMeasure d (by omega) x r at hmf
    rw [integral_translatedUniformSphere_eq_average_of_stronglyMeasurable d (by omega) x r f
      hm.stronglyMeasurable] at hmf
    have hcongr : PDE.Internal.sphereAverage x r g = PDE.Internal.sphereAverage x r f := by
      unfold PDE.Internal.sphereAverage
      rw [average_eq, average_eq]
      congr 1
      apply integral_congr_ae
      exact ae_of_all _ fun omega => by
        apply hloc
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le,
          mem_sphere_zero_iff_norm.mp omega.2, mul_one]
        exact hrs
    exact hcongr.trans (hmf.symm.trans (hloc x (mem_ball_self hs)).symm)
  calc
    Δ f x = Δ g x := (laplacian_congr_nhds he).eq_of_nhds
    _ = 0 := laplacian_eq_zero_of_spherical_mean d (by omega) g (hg.of_le (by norm_num)) x hs hmean

theorem hittingProbability_harmonicOnNhd (d : ℕ) (hd : 3 ≤ d)
    (U : Set (Ambient d)) (hU : IsOpen U) (A : Set (Ambient d)) (hA : MeasurableSet A) :
    HarmonicOnNhd (hittingProbability d U hU A) U := by
  intro x hx
  refine ⟨?_, ?_⟩
  · exact ((hittingProbability_contDiffOn d hd U hU A hA x hx).contDiffAt
      (hU.mem_nhds hx)).of_le (by norm_num)
  · filter_upwards [hU.mem_nhds hx] with y hy
    exact hittingProbability_laplacian_eq_zero d hd U hU A hA y hy


end HarmonicMeasure.Heat
