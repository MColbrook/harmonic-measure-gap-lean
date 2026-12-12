module

public import KelvinHarmonic
public import BrownianHittingHarmonic

@[expose] public section


/-! Harmonicity and smoothness of the literal Kelvin transform of the actual
Brownian Borel landing probability. The source compact set lies in the
half-ball. The transform is considered on the punctured unit ball, with
no removable-extension assumption and no nonpolar-target premise. -/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory Metric InnerProductSpace
open HarmonicMeasure.Reduction
open scoped Topology ContDiff RealInnerProductSpace Laplacian
namespace HarmonicMeasure.Potential

theorem unitInversion_mem_compl_of_halfBall (d : ℕ) {K : Set (Euclidean d)}
    (hHalf : K⊆closedBall (0 : Euclidean d) (1/2)) {x : Euclidean d}
    (hx : x≠0) (hnorm : ‖x‖<1) : unitInversion d x∈Kᶜ := by
  have hrp : 0<‖x‖ := norm_pos_iff.mpr hx
  have hi : 1<‖x‖⁻¹ := (one_lt_inv₀ hrp).mpr hnorm
  intro hK
  have hb := mem_closedBall_zero_iff.mp (hHalf hK)
  rw [norm_unitInversion] at hb
  linarith

end HarmonicMeasure.Potential
namespace HarmonicMeasure.Heat
open Potential

theorem kelvin_hitting_harmonicOnNhd (d : ℕ) (hd : 3≤d)
    (K : Set (Ambient d)) (hK : IsCompact K)
    (hHalf : K⊆closedBall (0 : Ambient d) (1/2))
    (A : Set (Ambient d)) (hA : MeasurableSet A) :
    HarmonicOnNhd (kelvinTransform d (hittingProbability d Kᶜ hK.isClosed.isOpen_compl A))
      (ball (0 : Ambient d) 1\{0}) := by
  have hb := hittingProbability_harmonicOnNhd d hd Kᶜ hK.isClosed.isOpen_compl A hA
  intro x hx
  have hx0 : x≠0 := by simpa only [mem_singleton_iff] using hx.2
  have hi := unitInversion_mem_compl_of_halfBall d hHalf hx0 (mem_ball_zero_iff.mp hx.1)
  exact harmonicAt_kelvinTransform d hx0 (hb _ hi)

theorem kelvin_hitting_contDiffOn (d : ℕ) (hd : 3≤d)
    (K : Set (Ambient d)) (hK : IsCompact K)
    (hHalf : K⊆closedBall (0 : Ambient d) (1/2))
    (A : Set (Ambient d)) (hA : MeasurableSet A) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (kelvinTransform d (hittingProbability d Kᶜ hK.isClosed.isOpen_compl A))
      (ball (0 : Ambient d) 1\{0}) := by
  intro x hx
  have hx0 : x≠0 := by simpa only [mem_singleton_iff] using hx.2
  have hi := unitInversion_mem_compl_of_halfBall d hHalf hx0 (mem_ball_zero_iff.mp hx.1)
  have hs := ((hittingProbability_contDiffOn d hd Kᶜ hK.isClosed.isOpen_compl A hA _ hi).contDiffAt
    (hK.isClosed.isOpen_compl.mem_nhds hi))
  exact (kelvinTransform_contDiffAt d _ hx0 hs).contDiffWithinAt

end HarmonicMeasure.Heat
