module

public import HarmonicMeasure.ContactGeometry.ContactMaximum

@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace

namespace HarmonicMeasure.Contact

theorem tangent_ball_inner_bound (d : ℕ) (x n z : Ambient d)
    (hn : ‖n‖ = 1) (r : ℝ) (hr : 0 < r)
    (hz : z ∈ Metric.closedBall (x - r • n) r) :
    inner ℝ n (z - x) ≤ -(‖z - x‖ ^ 2) / (2 * r) := by
  have hnorm : ‖(z - x) + r • n‖ ≤ r := by
    have heq : z - (x - r • n) = (z - x) + r • n := by abel
    simpa only [Metric.mem_closedBall, dist_eq_norm, heq] using hz
  have hsq : ‖(z - x) + r • n‖ ^ 2 ≤ r ^ 2 := by
    have h := mul_nonneg (sub_nonneg.mpr hnorm)
      (add_nonneg hr.le (norm_nonneg ((z - x) + r • n)))
    nlinarith
  rw [norm_add_sq_real] at hsq
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hn, mul_one, inner_smul_right] at hsq
  have hcomm : inner ℝ (z - x) n = inner ℝ n (z - x) := real_inner_comm _ _
  rw [hcomm] at hsq
  apply (le_div_iff₀ (by positivity : 0 < 2 * r)).mpr
  nlinarith

theorem tangent_balls_nested (d : ℕ) (x n : Ambient d) (hn : ‖n‖ ≤ 1)
    (r R : ℝ) (hrR : r ≤ R) :
    Metric.closedBall (x - r • n) r ⊆ Metric.closedBall (x - R • n) R := by
  have hcenter : dist (x - r • n) (x - R • n) ≤ R - r := by
    rw [dist_eq_norm]
    have heq : (x - r • n) - (x - R • n) = (R - r) • n := by module
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hrR)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hrR)
  intro z hz
  apply Metric.mem_closedBall.mpr
  calc
    dist z (x - R • n) ≤ dist z (x - r • n) + dist (x - r • n) (x - R • n) := dist_triangle _ _ _
    _ ≤ r + (R - r) := add_le_add (Metric.mem_closedBall.mp hz) hcenter
    _ = R := by ring

def contactRadii (d : ℕ) (v : Ambient d → ℝ) (x : Ambient d) : Set ℝ :=
  {r | 0 < r ∧ x ∈ Metric.closedBall (x - r • unitGradient (gradient v x)) r ∧
    IsMaxOn v (Metric.closedBall (x - r • unitGradient (gradient v x)) r) x}

theorem point_in_tangent_ball (d : ℕ) (x n : Ambient d) (hn : ‖n‖ ≤ 1)
    (r : ℝ) (hr : 0 ≤ r) : x ∈ Metric.closedBall (x - r • n) r := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  have heq : x - (x - r • n) = r • n := by abel
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hn hr

theorem contactRadii_downward_closed (d : ℕ) (v : Ambient d → ℝ)
    (x : Ambient d) {r R : ℝ} (hR : R ∈ contactRadii d v x)
    (hr : 0 < r) (hrR : r ≤ R) : r ∈ contactRadii d v x := by
  refine ⟨hr, point_in_tangent_ball d x _ (unitGradient_norm_le_one _) r hr.le, ?_⟩
  intro z hz
  exact hR.2.2 (tangent_balls_nested d x _ (unitGradient_norm_le_one _) r R hrR hz)

theorem contactRadii_interval_property (d : ℕ) (v : Ambient d → ℝ)
    (x : Ambient d) {a b c : ℝ} (ha : a ∈ contactRadii d v x)
    (hb : b ∈ contactRadii d v x) (hac : a ≤ c) (hcb : c ≤ b) :
    c ∈ contactRadii d v x :=
  contactRadii_downward_closed d v x hb (ha.1.trans_le hac) hcb

end HarmonicMeasure.Contact

