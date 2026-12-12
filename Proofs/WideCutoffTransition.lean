module

public import CutoffTransitionGeometry
public import Mathlib.Analysis.Calculus.FDeriv.Congr

@[expose] public section


/-! Literal transition geometry for a genuine smooth cutoff equal to one
near the closed radius-two ball, supported in the radius-three ball.
The derivative support and the unit contact shift are both retained. -/
noncomputable section
open Filter Set Metric
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace Pointwise
namespace HarmonicMeasure.Contact
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

theorem wide_cutoff_transition_exterior (d : ℕ) (ψ : Ambient d → ℝ)
    (hOne : ∀ y∈closedBall (0 : Ambient d) 2,∀ᶠ x in 𝓝 y,ψ x=1)
    (hSupp : tsupport ψ⊆ball (0 : Ambient d) 3)
    (x : Ambient d) (hx : x∈cutoffTransitionRegion d ψ) :
    1≤‖x‖ ∧ ‖x‖≤4 := by
  obtain ⟨z,hz,e,he,rfl⟩ := hx
  have hzUpper : ‖z‖<3 := by
    simpa only [mem_ball,dist_zero_right] using hSupp (tsupport_fderiv_subset ℝ hz)
  have heNorm : ‖e‖≤1 := by simpa only [mem_closedBall,dist_zero_right] using he
  have hzLower : 2≤‖z‖ := by
    by_contra hn
    have hzBall : z∈closedBall (0 : Ambient d) 2 := by
      simpa only [mem_closedBall,dist_zero_right] using (le_of_lt (lt_of_not_ge hn))
    have hEq : ψ=ᶠ[𝓝 z] (fun _ : Ambient d => (1 : ℝ)) := hOne z hzBall
    have hD : fderiv ℝ ψ=ᶠ[𝓝 z] (fun _ : Ambient d => (0 : Ambient d →L[ℝ] ℝ)) := by
      filter_upwards [hEq.fderiv (𝕜 := ℝ)] with y hy
      simpa only [fderiv_const_apply] using hy
    exact (notMem_tsupport_iff_eventuallyEq.mpr hD) hz
  constructor
  · have ht := norm_le_norm_sub_add z (z+e)
    have heq : z-(z+e)=-e := by abel
    rw [heq,norm_neg] at ht
    linarith
  · exact (norm_add_le z e).trans (by linarith)

end HarmonicMeasure.Contact
