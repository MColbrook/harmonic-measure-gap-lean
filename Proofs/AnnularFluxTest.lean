module

public import LocalHarmonicTest

@[expose] public section


/-! One genuine smooth compact probability-flux test. It is one on the
closed unit ball and its actual Laplacian is supported strictly outside that
ball, inside the fixed radius5/4 carrier. Mathlib smooth Urysohn is reused. -/
noncomputable section
open Filter Set MeasureTheory Metric InnerProductSpace
open HarmonicMeasure.Reduction
open scoped Topology ContDiff Laplacian
namespace HarmonicMeasure.Annular
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

theorem exists_annular_unit_flux_test (d : ℕ) :
    ∃ φ : Ambient d → ℝ,ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      (∀ x∈closedBall (0 : Ambient d) 1,φ x=1) ∧
      tsupport φ⊆ball (0 : Ambient d) (5/4) ∧
      ∀ x : Ambient d,Δ φ x≠0 → 1<‖x‖ ∧ ‖x‖≤(5/4 : ℝ) := by
  have hClosure : closure (ball (0 : Ambient d) (9/8))⊆closedBall (0 : Ambient d) (9/8) :=
    closure_minimal ball_subset_closedBall isClosed_closedBall
  have hComp : IsCompact (closure (ball (0 : Ambient d) (9/8))) :=
    (isCompact_closedBall (0 : Ambient d) (9/8)).of_isClosed_subset isClosed_closure hClosure
  obtain ⟨φ,hφ,_hRange,hcφ,hSupp,r,hr,hEq⟩ := compact_core_smooth_cutoff
    (closedBall (0 : Ambient d) 1) (ball (0 : Ambient d) (9/8)) (isCompact_closedBall _ _)
    isOpen_ball (closedBall_subset_ball (by norm_num)) hComp
  have hSupp' : tsupport φ⊆ball (0 : Ambient d) (5/4) :=
    hSupp.trans (hClosure.trans (closedBall_subset_ball (by norm_num)))
  refine ⟨φ,hφ,hcφ,?_,hSupp',?_⟩
  · intro x hx
    exact hEq x hx x (by simpa only [sub_self,norm_zero] using hr)
  · intro x hx
    have hLow : 1<‖x‖ := by
      by_contra hn
      have hxA : x∈closedBall (0 : Ambient d) 1 := by
        simpa only [mem_closedBall,dist_zero_right] using le_of_not_gt hn
      have he : φ=ᶠ[𝓝 x](fun _ => 1) := by
        filter_upwards [Metric.ball_mem_nhds x hr] with y hy
        apply hEq x hxA y
        simpa only [mem_ball,dist_eq_norm,norm_sub_rev] using hy
      have hLap := laplacian_eq_of_eventuallyEq d φ (fun _ => 1) x he
      exact hx (by simpa only [laplacian_const,Pi.zero_apply] using hLap)
    have hxS : x∈tsupport φ := by
      by_contra hn
      exact hx (laplacian_zero_outside_tsupport d φ x hn)
    have hn : ‖x‖<(5/4 : ℝ) := by simpa only [mem_ball,dist_zero_right] using hSupp' hxS
    exact ⟨hLow,hn.le⟩

end HarmonicMeasure.Annular
