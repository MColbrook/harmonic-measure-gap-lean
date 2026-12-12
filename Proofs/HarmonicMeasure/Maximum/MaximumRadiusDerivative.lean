module

public import HarmonicMeasure.Maximum.MaximumActive
public import HarmonicMeasure.Maximum.MaximumRegularity

@[expose] public section


/-!
The actual radial derivative of Q equals the gradient magnitude at an
active point.  This is proved by touching Q with a genuine normalized ray,
not taken as an envelope identity.  Combining the two partial derivatives
gives the Hamilton--Jacobi identity wherever both partials exist.
-/
noncomputable section
open MeasureTheory Set Filter
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace

namespace HarmonicMeasure.Contact

theorem ballMaximum_active_radius_deriv (d : ℕ) (hd : 0 < d)
    (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) (r : ℝ) (hr : 0 < r)
    (y x : Ambient d) (hx : x ∈ Metric.closedBall y r)
    (heq : v x = ballMaximum d v r y)
    (htrace : ∀ z ∈ Metric.closedBall y r, 0 < hessianTrace v z)
    (hR : DifferentiableAt ℝ (fun s : ℝ => ballMaximum d v s y) r) :
    deriv (fun s : ℝ => ballMaximum d v s y) r = ‖gradient v x‖ := by
  have hm : IsMaxOn v (Metric.closedBall y r) x := by
    intro z hz
    exact (le_ballMaximum d v hv.continuous r hr.le y z hz).trans_eq heq.symm
  have hg := maximizer_gradient_ne_zero d hd v hv r hr y x hx hm htrace
  obtain ⟨hxS, hgn, hout, hcenter⟩ := maximizer_is_genuine_contact d hd v hv r hr y x hx hm htrace
  let n := unitGradient (gradient v x)
  have hn : ‖n‖ ≤ 1 := unitGradient_norm_le_one _
  have hp : y + r • n = x := ((sub_eq_iff_eq_add).mp hcenter.symm).symm
  have hline : HasDerivAt (fun s : ℝ => y + s • n) n r := by
    convert (hasDerivAt_const r y).add ((hasDerivAt_id r).smul_const n) using 1 <;> simp
    funext s
    rfl
  have hc := (hv.differentiable (by simp) (y + r • n)).hasFDerivAt.comp_hasDerivAt r hline
  have hRay : HasDerivAt (fun s : ℝ => v (y + s • n)) ‖gradient v x‖ r := by
    have hvalue : (fderiv ℝ v (y + r • n)) n = ‖gradient v x‖ := by
      rw [hp, ← inner_gradient_left]
      exact inner_unitGradient d (gradient v x) hg
    rw [← hvalue]
    convert! hc using 1
  have hmin : IsLocalMin (fun s : ℝ => ballMaximum d v s y - v (y + s • n)) r := by
    change ∀ᶠ s in 𝓝 r, ballMaximum d v r y - v (y + r • n) ≤
      ballMaximum d v s y - v (y + s • n)
    filter_upwards [Ioi_mem_nhds hr] with s hs
    have hle := le_ballMaximum d v hv.continuous s hs.le y (y + s • n)
      (normalized_point_mem_ball d s hs.le y n hn)
    simpa only [hp, heq, sub_self] using sub_nonneg.mpr hle
  exact sub_eq_zero.mp (hmin.hasDerivAt_eq_zero (hR.hasDerivAt.sub hRay))

theorem ballMaximum_radius_deriv_pos (d : ℕ) (hd : 0 < d)
    (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) (r : ℝ) (hr : 0 < r)
    (y : Ambient d) (htrace : ∀ z ∈ Metric.closedBall y r, 0 < hessianTrace v z)
    (hR : DifferentiableAt ℝ (fun s : ℝ => ballMaximum d v s y) r) :
    0 < deriv (fun s : ℝ => ballMaximum d v s y) r := by
  obtain ⟨x, hx, heq, hm⟩ := ballMaximum_attained d v hv.continuous r hr.le y
  rw [ballMaximum_active_radius_deriv d hd v hv r hr y x hx heq htrace hR]
  exact norm_pos_iff.mpr (maximizer_gradient_ne_zero d hd v hv r hr y x hx hm htrace)

theorem ballMaximum_hamilton_jacobi (d : ℕ) (hd : 0 < d)
    (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) (r : ℝ) (hr : 0 < r)
    (y : Ambient d) (htrace : ∀ z ∈ Metric.closedBall y r, 0 < hessianTrace v z)
    (hR : DifferentiableAt ℝ (fun s : ℝ => ballMaximum d v s y) r)
    (hQ : DifferentiableAt ℝ (ballMaximum d v r) y) :
    deriv (fun s : ℝ => ballMaximum d v s y) r = ‖gradient (ballMaximum d v r) y‖ := by
  obtain ⟨x, hx, heq, hm⟩ := ballMaximum_attained d v hv.continuous r hr.le y
  rw [ballMaximum_active_radius_deriv d hd v hv r hr y x hx heq htrace hR,
    ballMaximum_active_gradient d v hv r hr.le y x hx heq hQ]

end HarmonicMeasure.Contact

