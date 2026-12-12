module

public import HarmonicMeasure.Maximum.MaximumRadiusDerivative
public import HarmonicMeasure.Maximum.MaximumAlmostEverywhere
public import Mathlib.MeasureTheory.Group.Measure

@[expose] public section


/-! Joint Rademacher regularity of the actual Q on the open positive-radius
halfspace, and its actual almost-everywhere Hamilton--Jacobi equation. -/
noncomputable section
open MeasureTheory Set Filter
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace

namespace HarmonicMeasure.Contact

theorem ballMaximum_joint_lipschitzOn (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (y : Ambient d) (S T : ℝ) (hS : 0 ≤ S) (hT : 0 < T) :
    ∃ K : NNReal, LipschitzOnWith K
      (fun p : ℝ × Ambient d => ballMaximum d v p.1 p.2)
      (Set.Ioc (0 : ℝ) T ×ˢ Metric.closedBall y S) := by
  obtain ⟨M, hM, hg⟩ := exists_positive_gradient_bound d v hv y (S + T) (by linarith)
  refine ⟨⟨2 * M, by positivity⟩, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro p hp q hq
  change dist (ballMaximum d v p.1 p.2) (ballMaximum d v q.1 q.2) ≤ (2 * M) * dist p q
  have hb := ballMaximum_abs_sub_le_of_gradient_bound d v hv y p.2 q.2 S T M p.1 q.1
    hM.le hg hp.2 hq.2 hp.1.1 hq.1.1 hp.1.2 hq.1.2
  have hfst : |p.1 - q.1| ≤ dist p q := by
    rw [Prod.dist_eq, Real.dist_eq]
    exact le_max_left _ _
  have hsnd : ‖p.2 - q.2‖ ≤ dist p q := by
    rw [Prod.dist_eq, dist_eq_norm]
    exact le_max_right _ _
  rw [Real.dist_eq]
  exact hb.trans (by nlinarith [mul_le_mul_of_nonneg_left (add_le_add hsnd hfst) hM.le])

theorem ballMaximum_joint_ae_differentiable (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) :
    ∀ᵐ p : ℝ × Ambient d ∂((volume : Measure ℝ).prod (volume : Measure (Ambient d))), 0 < p.1 →
      DifferentiableAt ℝ (fun q : ℝ × Ambient d => ballMaximum d v q.1 q.2) p := by
  have hn (n : ℕ) : ∀ᵐ p : ℝ × Ambient d ∂((volume : Measure ℝ).prod (volume : Measure (Ambient d))),
      p ∈ Set.Ioo (0 : ℝ) ((n : ℝ) + 1) ×ˢ Metric.ball (0 : Ambient d) ((n : ℝ) + 1) →
      DifferentiableAt ℝ (fun q : ℝ × Ambient d => ballMaximum d v q.1 q.2) p := by
    obtain ⟨K, hK⟩ := ballMaximum_joint_lipschitzOn d v hv 0 ((n : ℝ) + 1) ((n : ℝ) + 1)
      (by positivity) (by positivity)
    filter_upwards [hK.ae_differentiableWithinAt_of_mem (μ := (volume : Measure ℝ).prod (volume : Measure (Ambient d)))] with p hp hpO
    have hsub : Set.Ioo (0 : ℝ) ((n : ℝ) + 1) ×ˢ Metric.ball (0 : Ambient d) ((n : ℝ) + 1) ⊆
        Set.Ioc (0 : ℝ) ((n : ℝ) + 1) ×ˢ Metric.closedBall (0 : Ambient d) ((n : ℝ) + 1) := by
      intro q hq
      exact ⟨⟨hq.1.1, hq.1.2.le⟩, Metric.ball_subset_closedBall hq.2⟩
    exact (hp (hsub hpO)).differentiableAt
      (mem_of_superset ((isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds hpO) hsub)
  filter_upwards [ae_all_iff.mpr hn] with p hp hr
  obtain ⟨n, hn⟩ := exists_nat_gt (max p.1 ‖p.2‖)
  apply hp n
  refine ⟨⟨hr, ?_⟩, ?_⟩
  · linarith [le_max_left p.1 ‖p.2‖]
  · simp only [Metric.mem_ball, dist_zero_right]
    linarith [le_max_right p.1 ‖p.2‖]

theorem ballMaximum_joint_ae_hamilton_jacobi (d : ℕ) (hd : 0 < d)
    (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) (htrace : ∀ z, 0 < hessianTrace v z) :
    ∀ᵐ p : ℝ × Ambient d ∂((volume : Measure ℝ).prod (volume : Measure (Ambient d))), 0 < p.1 →
      deriv (fun s : ℝ => ballMaximum d v s p.2) p.1 =
        ‖gradient (ballMaximum d v p.1) p.2‖ := by
  filter_upwards [ballMaximum_joint_ae_differentiable d v hv] with p hp hr
  have hQ := hp hr
  have hc : DifferentiableAt ℝ (ballMaximum d v p.1) p.2 := by
    have hmap : DifferentiableAt ℝ (fun z : Ambient d => (p.1, z)) p.2 := by fun_prop
    have hcomp : DifferentiableAt ℝ ((fun q : ℝ × Ambient d => ballMaximum d v q.1 q.2) ∘
        (fun z : Ambient d => (p.1, z))) p.2 := hQ.comp p.2 hmap
    convert! hcomp using 1
  have hR : DifferentiableAt ℝ (fun s : ℝ => ballMaximum d v s p.2) p.1 := by
    have hmap : DifferentiableAt ℝ (fun s : ℝ => (s, p.2)) p.1 := by fun_prop
    have hcomp : DifferentiableAt ℝ ((fun q : ℝ × Ambient d => ballMaximum d v q.1 q.2) ∘
        (fun s : ℝ => (s, p.2))) p.1 := hQ.comp p.1 hmap
    convert! hcomp using 1
  exact ballMaximum_hamilton_jacobi d hd v hv p.1 hr p.2 (fun z _ => htrace z) hR hc

end HarmonicMeasure.Contact

