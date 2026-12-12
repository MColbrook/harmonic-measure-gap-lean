module

public import HarmonicMeasure.ContactGeometry.ContactTaylor
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section


/-!
Regularity of the actual maximum over Euclidean closed balls.  The bounds
come from the gradient of v on a compact ball; no regularity of the maximum
is assumed.  Reuses Mathlib's compact-extremum and convex mean-value proofs.
-/
noncomputable section
open MeasureTheory Set Filter
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace

namespace HarmonicMeasure.Contact

theorem le_ballMaximum (d : ℕ) (v : Ambient d → ℝ) (hv : Continuous v)
    (r : ℝ) (hr : 0 ≤ r) (y z : Ambient d) (hz : z ∈ Metric.closedBall y r) :
    v z ≤ ballMaximum d v r y := by
  obtain ⟨x, hx, heq, hmax⟩ := ballMaximum_attained d v hv r hr y
  exact (hmax hz).trans_eq heq

theorem normalized_point_mem_ball (d : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (y a : Ambient d) (ha : ‖a‖ ≤ 1) :
    y + r • a ∈ Metric.closedBall y r := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left ha hr

theorem ballMaximum_normalized_attained (d : ℕ) (v : Ambient d → ℝ)
    (hv : Continuous v) (r : ℝ) (hr : 0 < r) (y : Ambient d) :
    ∃ a : Ambient d, ‖a‖ ≤ 1 ∧ v (y + r • a) = ballMaximum d v r y := by
  obtain ⟨x, hx, heq, hm⟩ := ballMaximum_attained d v hv r hr.le y
  refine ⟨r⁻¹ • (x - y), ?_, ?_⟩
  · have hn : ‖x - y‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    calc
      r⁻¹ * ‖x - y‖ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hr.le)
      _ = 1 := inv_mul_cancel₀ hr.ne'
  · simpa only [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel] using heq

theorem normalized_point_mem_larger_ball (d : ℕ) (y₀ y a : Ambient d)
    (S T r : ℝ) (hy : y ∈ Metric.closedBall y₀ S) (hr : 0 ≤ r) (hrT : r ≤ T)
    (ha : ‖a‖ ≤ 1) : y + r • a ∈ Metric.closedBall y₀ (S + T) := by
  have hyN : ‖y - y₀‖ ≤ S := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hy
  rw [Metric.mem_closedBall, dist_eq_norm]
  have heq : y + r • a - y₀ = (y - y₀) + r • a := by abel
  rw [heq]
  calc
    ‖(y - y₀) + r • a‖ ≤ ‖y - y₀‖ + ‖r • a‖ := norm_add_le _ _
    _ = ‖y - y₀‖ + r * ‖a‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
    _ ≤ S + r := add_le_add hyN (by simpa using mul_le_mul_of_nonneg_left ha hr)
    _ ≤ S + T := add_le_add_right hrT S

theorem normalized_points_distance (d : ℕ) (y₁ y₂ a : Ambient d)
    (r₁ r₂ : ℝ) (ha : ‖a‖ ≤ 1) :
    ‖(y₁ + r₁ • a) - (y₂ + r₂ • a)‖ ≤ ‖y₁ - y₂‖ + |r₁ - r₂| := by
  have heq : (y₁ + r₁ • a) - (y₂ + r₂ • a) = (y₁ - y₂) + (r₁ - r₂) • a := by module
  rw [heq]
  calc
    ‖(y₁ - y₂) + (r₁ - r₂) • a‖ ≤ ‖y₁ - y₂‖ + ‖(r₁ - r₂) • a‖ := norm_add_le _ _
    _ = ‖y₁ - y₂‖ + |r₁ - r₂| * ‖a‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖y₁ - y₂‖ + |r₁ - r₂| := by simpa only [mul_one] using add_le_add (le_refl ‖y₁ - y₂‖) (mul_le_mul_of_nonneg_left ha (abs_nonneg (r₁ - r₂)))

theorem fderiv_norm_eq_gradient_norm (d : ℕ) (v : Ambient d → ℝ) (x : Ambient d) :
    ‖fderiv ℝ v x‖ = ‖gradient v x‖ := by
  rw [← toDual_gradient]
  exact (InnerProductSpace.toDual ℝ (Ambient d)).norm_map _

theorem exists_positive_gradient_bound (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (y : Ambient d) (R : ℝ) (hR : 0 ≤ R) :
    ∃ M : ℝ, 0 < M ∧ ∀ z ∈ Metric.closedBall y R, ‖gradient v z‖ ≤ M := by
  obtain ⟨x, hx, hm⟩ := (isCompact_closedBall y R).exists_isMaxOn
    ⟨y, Metric.mem_closedBall_self hR⟩ (smooth_gradient d v hv).continuous.norm.continuousOn
  refine ⟨‖gradient v x‖ + 1, by positivity, ?_⟩
  intro z hz
  exact (hm hz).trans (by linarith)

theorem ballMaximum_sub_le_of_gradient_bound (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (y₀ y₁ y₂ : Ambient d) (S T M r₁ r₂ : ℝ)
    (hM : 0 ≤ M) (hgrad : ∀ z ∈ Metric.closedBall y₀ (S + T), ‖gradient v z‖ ≤ M)
    (hy₁ : y₁ ∈ Metric.closedBall y₀ S) (hy₂ : y₂ ∈ Metric.closedBall y₀ S)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₁T : r₁ ≤ T) (hr₂T : r₂ ≤ T) :
    ballMaximum d v r₁ y₁ - ballMaximum d v r₂ y₂ ≤ M * (‖y₁ - y₂‖ + |r₁ - r₂|) := by
  obtain ⟨a, ha, heq⟩ := ballMaximum_normalized_attained d v hv.continuous r₁ hr₁ y₁
  have hx₁ := normalized_point_mem_larger_ball d y₀ y₁ a S T r₁ hy₁ hr₁.le hr₁T ha
  have hx₂ := normalized_point_mem_larger_ball d y₀ y₂ a S T r₂ hy₂ hr₂.le hr₂T ha
  have hder : ∀ z ∈ Metric.closedBall y₀ (S + T), ‖fderiv ℝ v z‖ ≤ M := by
    intro z hz
    rw [fderiv_norm_eq_gradient_norm d v z]
    exact hgrad z hz
  have hmvt := (convex_closedBall y₀ (S + T)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hv.differentiable (by simp) z) hder hx₂ hx₁
  have hlow := le_ballMaximum d v hv.continuous r₂ hr₂.le y₂ (y₂ + r₂ • a)
    (normalized_point_mem_ball d r₂ hr₂.le y₂ a ha)
  calc
    _ ≤ v (y₁ + r₁ • a) - v (y₂ + r₂ • a) := by rw [heq]; linarith only [hlow]
    _ ≤ |v (y₁ + r₁ • a) - v (y₂ + r₂ • a)| := le_abs_self _
    _ ≤ M * ‖(y₁ + r₁ • a) - (y₂ + r₂ • a)‖ := by simpa only [Real.norm_eq_abs] using hmvt
    _ ≤ M * (‖y₁ - y₂‖ + |r₁ - r₂|) :=
      mul_le_mul_of_nonneg_left (normalized_points_distance d y₁ y₂ a r₁ r₂ ha) hM

theorem ballMaximum_abs_sub_le_of_gradient_bound (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (y₀ y₁ y₂ : Ambient d) (S T M r₁ r₂ : ℝ)
    (hM : 0 ≤ M) (hgrad : ∀ z ∈ Metric.closedBall y₀ (S + T), ‖gradient v z‖ ≤ M)
    (hy₁ : y₁ ∈ Metric.closedBall y₀ S) (hy₂ : y₂ ∈ Metric.closedBall y₀ S)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₁T : r₁ ≤ T) (hr₂T : r₂ ≤ T) :
    |ballMaximum d v r₁ y₁ - ballMaximum d v r₂ y₂| ≤ M * (‖y₁ - y₂‖ + |r₁ - r₂|) := by
  apply abs_sub_le_iff.mpr
  constructor
  · exact ballMaximum_sub_le_of_gradient_bound d v hv y₀ y₁ y₂ S T M r₁ r₂
      hM hgrad hy₁ hy₂ hr₁ hr₂ hr₁T hr₂T
  · simpa only [norm_sub_rev, abs_sub_comm] using
      ballMaximum_sub_le_of_gradient_bound d v hv y₀ y₂ y₁ S T M r₂ r₁
        hM hgrad hy₂ hy₁ hr₂ hr₁ hr₂T hr₁T

theorem ballMaximum_locally_lipschitz_bound (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (y₀ : Ambient d) (T : ℝ) (hT : 0 < T) :
    ∃ M : ℝ, 0 < M ∧ ∀ y₁ ∈ Metric.closedBall y₀ 1, ∀ y₂ ∈ Metric.closedBall y₀ 1,
      ∀ r₁ ∈ Set.Ioc (0 : ℝ) T, ∀ r₂ ∈ Set.Ioc (0 : ℝ) T,
      |ballMaximum d v r₁ y₁ - ballMaximum d v r₂ y₂| ≤ M * (‖y₁ - y₂‖ + |r₁ - r₂|) := by
  obtain ⟨M, hM, hgrad⟩ := exists_positive_gradient_bound d v hv y₀ (1 + T) (by linarith)
  refine ⟨M, hM, ?_⟩
  intro y₁ hy₁ y₂ hy₂ r₁ hr₁ r₂ hr₂
  exact ballMaximum_abs_sub_le_of_gradient_bound d v hv y₀ y₁ y₂ 1 T M r₁ r₂
    hM.le hgrad hy₁ hy₂ hr₁.1 hr₂.1 hr₁.2 hr₂.2

theorem ballMaximum_center_lipschitzOn (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (r : ℝ) (hr : 0 < r) (y₀ : Ambient d) :
    ∃ K : NNReal, LipschitzOnWith K (ballMaximum d v r) (Metric.closedBall y₀ 1) := by
  obtain ⟨M, hM, hb⟩ := ballMaximum_locally_lipschitz_bound d v hv y₀ r hr
  refine ⟨⟨M, hM.le⟩, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro y₁ hy₁ y₂ hy₂
  change dist (ballMaximum d v r y₁) (ballMaximum d v r y₂) ≤ M * dist y₁ y₂
  simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs, sub_self, abs_zero, add_zero]
    using hb y₁ hy₁ y₂ hy₂ r ⟨hr, le_rfl⟩ r ⟨hr, le_rfl⟩

end HarmonicMeasure.Contact

