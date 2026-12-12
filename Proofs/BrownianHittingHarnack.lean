module

public import BrownianHittingHarmonic
public import C2HarmonicPositive

@[expose] public section


/-!
A local Harnack comparison for Borel hitting probabilities. Radial reproduction gives a smooth representative to which the harmonic ball comparison applies.
-/

noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap InnerProductSpace
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ContDiff Convolution ENNReal Laplacian

namespace HarmonicMeasure.Potential

theorem euclidean_nonnegative_harmonic_point_le_center (d : ℕ) (hd : 2 ≤ d)
    (g : Euclidean d → ℝ) (hg : ContDiff ℝ 2 g) (x : Euclidean d)
    (R : ℝ) (hR : 0 < R) (hLap : ∀ z ∈ ball x (2*R), Δ g z = 0)
    (hpos : ∀ z ∈ ball x (2*R), 0 ≤ g z) (y : Euclidean d) (hy : y ∈ closedBall x (R/2)) :
    g y ≤ (4 : ℝ)^d * g x := by
  let xN := PDE.Internal.toHilbert.symm x
  let yN := PDE.Internal.toHilbert.symm y
  let H : PDE.Vec d → ℝ := g ∘ PDE.Internal.toHilbert
  have hH : ContDiff ℝ 2 H := hg.comp PDE.Internal.toHilbert.contDiff
  have hpre : (PDE.Internal.toHilbert : PDE.Vec d → Euclidean d) ⁻¹' ball x (2*R) =
      PDE.euclideanBall xN (2*R) := by
    simpa only [xN, ContinuousLinearEquiv.apply_symm_apply] using
      PDE.Internal.preimage_ball_toHilbert xN (by positivity : 0 < 2*R)
  have hmap (z : PDE.Vec d) (hz : z ∈ PDE.euclideanBall xN (2*R)) :
      PDE.Internal.toHilbert z ∈ ball x (2*R) := by
    rw [←hpre] at hz
    exact hz
  have hcomp : H ∘ PDE.Internal.toHilbert.symm = g := by
    funext z
    simp only [H, Function.comp_def, ContinuousLinearEquiv.apply_symm_apply]
  have hHLap (z : PDE.Vec d) (hz : z ∈ PDE.euclideanBall xN (2*R)) :
      PDE.euclideanCoordLaplacian H z = 0 := by
    have he := PDE.Internal.laplacian_comp_toHilbert_symm_apply hH z
    rw [hcomp] at he
    exact he.symm.trans (hLap _ (hmap z hz))
  have hyN : yN ∈ PDE.euclideanClosedBall xN (R/2) := by
    rw [←PDE.Internal.preimage_closedBall_toHilbert xN (by positivity : 0 ≤ R/2)]
    simpa only [xN, yN, mem_preimage, ContinuousLinearEquiv.apply_symm_apply] using hy
  have hh := HarmonicMeasure.Annular.C2_nonnegative_harmonic_point_le_center hd H xN R hR
    hH.contDiffOn hHLap (fun z hz => hpos _ (hmap z hz)) yN hyN
  simpa only [H, xN, yN, Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using hh

end HarmonicMeasure.Potential
namespace HarmonicMeasure.Heat

theorem hittingProbability_point_le_center (d : ℕ) (hd : 3 ≤ d)
    (U : Set (Ambient d)) (hU : IsOpen U) (A : Set (Ambient d)) (hA : MeasurableSet A)
    (x : Ambient d) (R : ℝ) (hR : 0 < R) (hsub : ball x (4*R) ⊆ U)
    (y : Ambient d) (hy : y ∈ closedBall x (R/2)) :
    hittingProbability d U hU A y ≤ (4 : ℝ)^d * hittingProbability d U hU A x := by
  let f := hittingProbability d U hU A
  let g := radialMollifier d R ⋆[lsmul ℝ ℝ, volume] f
  have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
    (radialMollifier_hasCompactSupport d hR).contDiff_convolution_left
      (L := lsmul ℝ ℝ) (radialMollifier_contDiff d R)
      (hittingProbability_locallyIntegrable d U hU A hA)
  have hlocal (z : Ambient d) (hz : z ∈ ball x (3*R)) : g z = f z := by
    apply radialMollifier_convolution_hittingProbability_eq d hd U hU A hA z hR
    intro w hw
    apply hsub
    rw [mem_ball]
    have hz' : dist z x < 3*R := mem_ball.mp hz
    have hw' : dist w z ≤ R := mem_closedBall.mp hw
    have ht := dist_triangle w z x
    linarith
  have h32 : ball x (2*R) ⊆ ball x (3*R) := ball_subset_ball (by linarith)
  have h34 : ball x (3*R) ⊆ U := (ball_subset_ball (by linarith)).trans hsub
  have hLap (z : Ambient d) (hz : z ∈ ball x (2*R)) : Δ g z = 0 := by
    have he : g =ᶠ[𝓝 z] f := by
      filter_upwards [isOpen_ball.mem_nhds (h32 hz)] with w hw
      exact hlocal w hw
    rw [(laplacian_congr_nhds he).eq_of_nhds]
    exact hittingProbability_laplacian_eq_zero d hd U hU A hA z (h34 (h32 hz))
  have hPos (z : Ambient d) (hz : z ∈ ball x (2*R)) : 0 ≤ g z := by
    rw [hlocal z (h32 hz)]
    exact (hittingProbability_bounds d U hU A z).1
  have hh := euclidean_nonnegative_harmonic_point_le_center d (by omega) g (hg.of_le (by norm_num))
    x R hR hLap hPos y hy
  have hy3 : y ∈ ball x (3*R) := by
    have hn := mem_closedBall.mp hy
    apply mem_ball.mpr
    linarith
  rw [hlocal y hy3, hlocal x (mem_ball_self (by positivity : 0 < 3*R))] at hh
  exact hh

end HarmonicMeasure.Heat
