module

public import HarmonicMeasure.ContactGeometry.NormalDerivative
public import HarmonicMeasure.ContactGeometry.TangentGeometry
public import HarmonicMeasure.ContactGeometry.ContactHopf

@[expose] public section


/-! Strict interior comparison for actual tangent balls, and injectivity of
x↦x−r n(x) before an actual larger tangent-ball contact radius. -/
noncomputable section
open MeasureTheory Set Filter
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace

namespace HarmonicMeasure.Contact

theorem maximizer_strict_interior (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (r : ℝ) (y x : Ambient d)
    (hmax : IsMaxOn v (Metric.closedBall y r) x)
    (htrace : ∀ z ∈ Metric.ball y r, 0 < hessianTrace v z)
    (z : Ambient d) (hz : z ∈ Metric.ball y r) : v z < v x := by
  have hle : v z ≤ v x := hmax (Metric.ball_subset_closedBall hz)
  apply lt_of_le_of_ne hle
  intro heq
  have hzm : IsMaxOn v (Metric.closedBall y r) z := by
    intro w hw
    exact (hmax hw).trans_eq heq.symm
  have hs := maximizer_on_sphere_of_positive_trace d v hv r y z
    (Metric.ball_subset_closedBall hz) hzm htrace
  have hdist := Metric.mem_sphere.mp hs
  have hlt := Metric.mem_ball.mp hz
  linarith

theorem smaller_tangent_ball_punctured_inside (d : ℕ) (x n z : Ambient d)
    (hn : ‖n‖ = 1) (r R : ℝ) (hr : 0 < r) (hrR : r < R)
    (hz : z ∈ Metric.closedBall (x - r • n) r) (hzx : z ≠ x) :
    z ∈ Metric.ball (x - R • n) R := by
  have hR : 0 < R := hr.trans hrR
  have hi := tangent_ball_inner_bound d x n z hn r hr hz
  have hnorm : 0 < ‖z - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzx)
  have hsq : 0 < ‖z - x‖ ^ 2 := sq_pos_of_pos hnorm
  have hiMul : 2 * r * inner ℝ n (z - x) ≤ -(‖z - x‖ ^ 2) := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * r)).mp hi
    nlinarith
  have hiNeg : inner ℝ n (z - x) < 0 := by nlinarith
  have hstrict : ‖z - x‖ ^ 2 + 2 * R * inner ℝ n (z - x) < 0 := by
    have hp : 0 < (R - r) * (-inner ℝ n (z - x)) := mul_pos (sub_pos.mpr hrR) (neg_pos.mpr hiNeg)
    nlinarith
  have heq : z - (x - R • n) = (z - x) + R • n := by abel
  have hsqBig : ‖z - (x - R • n)‖ ^ 2 < R ^ 2 := by
    rw [heq, norm_add_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hR, hn, mul_one, inner_smul_right]
    have hcomm : inner ℝ (z - x) n = inner ℝ n (z - x) := real_inner_comm _ _
    rw [hcomm]
    nlinarith
  rw [Metric.mem_ball, dist_eq_norm]
  nlinarith [norm_nonneg (z - (x - R • n))]

def interiorContactSet (d : ℕ) (v : Ambient d → ℝ) (r : ℝ) : Set (Ambient d) :=
  {x | gradient v x ≠ 0 ∧ ∃ R : ℝ, r < R ∧ R ∈ contactRadii d v x}

theorem contactMap_injectiveOn_interiorContactSet (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (r : ℝ) (hr : 0 < r)
    (htrace : ∀ z, 0 < hessianTrace v z) :
    Set.InjOn (contactMap d v r) (interiorContactSet d v r) := by
  intro x hx z hz hmap
  by_contra hne
  obtain ⟨R, hrR, hR⟩ := hx.2
  obtain ⟨S, hrS, hS⟩ := hz.2
  have hRx := contactRadii_downward_closed d v x hR hr hrR.le
  have hSz := contactRadii_downward_closed d v z hS hr hrS.le
  have hzx : z ∈ Metric.closedBall (x - r • unitGradient (gradient v x)) r := by
    have heq : x - r • unitGradient (gradient v x) = z - r • unitGradient (gradient v z) := hmap
    rw [heq]
    exact hSz.2.1
  have hzin : z ∈ Metric.ball (x - R • unitGradient (gradient v x)) R :=
    smaller_tangent_ball_punctured_inside d x _ z (unitGradient_norm_eq_one d _ hx.1) r R hr hrR hzx (Ne.symm hne)
  have hlt := maximizer_strict_interior d v hv R (x - R • unitGradient (gradient v x)) x
    hR.2.2 (fun w _ => htrace w) z hzin
  have hreverse : v x ≤ v z := by
    apply hSz.2.2
    have heq : z - r • unitGradient (gradient v z) = x - r • unitGradient (gradient v x) := hmap.symm
    rw [heq]
    exact hRx.2.1
  linarith

end HarmonicMeasure.Contact

