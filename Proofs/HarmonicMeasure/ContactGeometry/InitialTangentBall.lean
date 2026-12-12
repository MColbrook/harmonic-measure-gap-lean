module

public import HarmonicMeasure.ContactGeometry.TangentGeometry
public import HarmonicMeasure.ContactGeometry.ContactNormal
public import HarmonicMeasure.ContactGeometry.ContactTaylor

@[expose] public section


/-!
At every noncritical point of a genuinely smooth function, all sufficiently
small inward tangent balls are actual sublevel balls. The Hessian bound and
the Taylor estimate are constructed and proved; they are not assumed as
contact-radius data.
-/
noncomputable section
open MeasureTheory Set Filter
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace

namespace HarmonicMeasure.Contact

theorem exists_initial_contact_interval (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (x : Ambient d) (hg : gradient v x ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → r ≤ R → r ∈ contactRadii d v x := by
  obtain ⟨M, hM, hH⟩ := exists_positive_hessian_bound d v hv x
  let g := ‖gradient v x‖
  let n := unitGradient (gradient v x)
  have hgpos : 0 < g := norm_pos_iff.mpr hg
  have hn : ‖n‖ = 1 := unitGradient_norm_eq_one d (gradient v x) hg
  have hgrad : gradient v x = g • n := by
    dsimp [g, n, unitGradient]
    rw [smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hg).ne', one_smul]
  let R : ℝ := min (1 / 2) (g / (4 * M))
  have hR : 0 < R := lt_min (by norm_num) (div_pos hgpos (by positivity))
  refine ⟨R, hR, ?_⟩
  intro r hr hrR
  have hrhalf : r ≤ 1 / 2 := hrR.trans (min_le_left _ _)
  have hrg : r ≤ g / (4 * M) := hrR.trans (min_le_right _ _)
  have hcoeff : M ≤ g / (2 * r) := by
    have h4 := (le_div_iff₀ (by positivity : 0 < 4 * M)).mp hrg
    apply (le_div_iff₀ (by positivity : 0 < 2 * r)).mpr
    nlinarith [mul_nonneg hr.le hM.le]
  have hxball := point_in_tangent_ball d x n hn.le r hr.le
  change 0 < r ∧ x ∈ Metric.closedBall (x - r • n) r ∧
    IsMaxOn v (Metric.closedBall (x - r • n) r) x
  refine ⟨hr, hxball, ?_⟩
  intro z hz
  have hzc : dist z (x - r • n) ≤ r := Metric.mem_closedBall.mp hz
  have hcx : dist (x - r • n) x ≤ r := by
    simpa only [dist_comm] using Metric.mem_closedBall.mp hxball
  have hzx : ‖z - x‖ ≤ 1 := by
    have hdist := dist_triangle z (x - r • n) x
    rw [dist_eq_norm z x] at hdist
    linarith
  have hTaylor := quadratic_upper_of_hessian_bound d v hv x M hM.le hH z hzx
  have hBall := tangent_ball_inner_bound d x n z hn r hr hz
  have hInner : inner ℝ (gradient v x) (z - x) = g * inner ℝ n (z - x) := by
    rw [hgrad, inner_smul_left]
    simp
  rw [hInner] at hTaylor
  have hloss : g * inner ℝ n (z - x) + M * ‖z - x‖ ^ 2 ≤ 0 := by
    have hG := mul_le_mul_of_nonneg_left hBall hgpos.le
    calc
      g * inner ℝ n (z - x) + M * ‖z - x‖ ^ 2 ≤
          g * (-(‖z - x‖ ^ 2) / (2 * r)) + M * ‖z - x‖ ^ 2 := by linarith
      _ = ‖z - x‖ ^ 2 * (M - g / (2 * r)) := by field_simp [hr.ne']; ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hcoeff)
  have hT : v z ≤ v x + (g * inner ℝ n (z - x) + M * ‖z - x‖ ^ 2) := by
    convert! hTaylor using 1 <;> ring
  exact hT.trans (by linarith only [hloss])

theorem contactRadii_nonempty (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (x : Ambient d) (hg : gradient v x ≠ 0) :
    (contactRadii d v x).Nonempty := by
  obtain ⟨R, hR, hall⟩ := exists_initial_contact_interval d v hv x hg
  exact ⟨R, hall R hR le_rfl⟩

end HarmonicMeasure.Contact

