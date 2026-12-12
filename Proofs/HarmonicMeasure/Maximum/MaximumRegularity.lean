module

public import HarmonicMeasure.Maximum.MaximumLipschitz
public import Mathlib.Analysis.Calculus.Rademacher

@[expose] public section


/-! Actual joint continuity, local Lipschitz regularity, and the resulting
almost-everywhere differentiability of the ball maximum. -/
noncomputable section
open MeasureTheory Set Filter
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace

namespace HarmonicMeasure.Contact

theorem ballMaximum_center_locallyLipschitz (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (r : ℝ) (hr : 0 < r) :
    LocallyLipschitz (ballMaximum d v r) := by
  intro y
  obtain ⟨K, hK⟩ := ballMaximum_center_lipschitzOn d v hv r hr y
  exact ⟨K, Metric.closedBall y 1, Metric.closedBall_mem_nhds y zero_lt_one, hK⟩

theorem ballMaximum_center_continuous (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (r : ℝ) (hr : 0 < r) :
    Continuous (ballMaximum d v r) :=
  (ballMaximum_center_locallyLipschitz d v hv r hr).continuous

theorem ballMaximum_joint_continuousAt (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (r : ℝ) (hr : 0 < r) (y : Ambient d) :
    ContinuousAt (fun p : ℝ × Ambient d => ballMaximum d v p.1 p.2) (r, y) := by
  obtain ⟨M, hM, hb⟩ := ballMaximum_locally_lipschitz_bound d v hv y (r + 1) (by linarith)
  rw [Metric.continuousAt_iff]
  intro ε hε
  let δ := min (r / 2) (min 1 (ε / (4 * M)))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, hδ, ?_⟩
  intro p hp
  have hfst : |p.1 - r| ≤ dist p (r, y) := by
    rw [Prod.dist_eq, Real.dist_eq]
    exact le_max_left _ _
  have hsnd : ‖p.2 - y‖ ≤ dist p (r, y) := by
    rw [Prod.dist_eq, dist_eq_norm]
    exact le_max_right _ _
  have hδr : δ ≤ r / 2 := min_le_left _ _
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδε : δ ≤ ε / (4 * M) := (min_le_right _ _).trans (min_le_right _ _)
  have hpr : |p.1 - r| < r / 2 := lt_of_le_of_lt hfst (hp.trans_le hδr)
  have hp0 : 0 < p.1 := by linarith [(abs_lt.mp hpr).1]
  have hpT : p.1 ≤ r + 1 := by
    have hlt : |p.1 - r| < 1 := lt_of_le_of_lt hfst (hp.trans_le hδ1)
    linarith [(abs_lt.mp hlt).2]
  have hpy : p.2 ∈ Metric.closedBall y 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hsnd.trans (hp.le.trans hδ1)
  have hbound := hb p.2 hpy y (Metric.mem_closedBall_self zero_le_one)
    p.1 ⟨hp0, hpT⟩ r ⟨hr, by linarith⟩
  have hD : dist p (r, y) < ε / (4 * M) := hp.trans_le hδε
  have hmul : 4 * M * dist p (r, y) < ε := by simpa only [mul_comm] using (lt_div_iff₀ (by positivity : 0 < 4 * M)).mp hD
  have hnon : 0 ≤ M * dist p (r, y) := mul_nonneg hM.le dist_nonneg
  rw [Real.dist_eq]
  exact lt_of_le_of_lt hbound (by nlinarith [mul_le_mul_of_nonneg_left (add_le_add hsnd hfst) hM.le])

theorem ballMaximum_center_lipschitzOn_closedBall (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (r : ℝ) (hr : 0 < r) (y : Ambient d) (S : ℝ) (hS : 0 ≤ S) :
    ∃ K : NNReal, LipschitzOnWith K (ballMaximum d v r) (Metric.closedBall y S) := by
  obtain ⟨M, hM, hg⟩ := exists_positive_gradient_bound d v hv y (S + r) (by linarith)
  refine ⟨⟨M, hM.le⟩, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro a ha b hb
  change dist (ballMaximum d v r a) (ballMaximum d v r b) ≤ M * dist a b
  have hbound := ballMaximum_abs_sub_le_of_gradient_bound d v hv y a b S r M r r
    hM.le hg ha hb hr hr le_rfl le_rfl
  simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs, sub_self, abs_zero, add_zero] using hbound

theorem ballMaximum_center_ae_differentiable (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (r : ℝ) (hr : 0 < r) :
    ∀ᵐ y : Ambient d ∂volume, DifferentiableAt ℝ (ballMaximum d v r) y := by
  have hlocal (n : ℕ) : ∀ᵐ y : Ambient d ∂volume,
      y ∈ Metric.ball (0 : Ambient d) ((n : ℝ) + 1) →
        DifferentiableAt ℝ (ballMaximum d v r) y := by
    obtain ⟨K, hK⟩ := ballMaximum_center_lipschitzOn_closedBall d v hv r hr 0
      ((n : ℝ) + 1) (by positivity)
    filter_upwards [hK.ae_differentiableWithinAt_of_mem (μ := volume)] with y hy hyB
    exact (hy (Metric.ball_subset_closedBall hyB)).differentiableAt
      (mem_of_superset (Metric.isOpen_ball.mem_nhds hyB) Metric.ball_subset_closedBall)
  filter_upwards [ae_all_iff.mpr hlocal] with y hy
  obtain ⟨n, hn⟩ := exists_nat_gt ‖y‖
  apply hy n
  simp only [Metric.mem_ball, dist_zero_right]
  linarith

end HarmonicMeasure.Contact

