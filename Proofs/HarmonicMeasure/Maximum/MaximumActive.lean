module

public import HarmonicMeasure.Maximum.MaximumLipschitz
public import HarmonicMeasure.ContactGeometry.ContactHopf

@[expose] public section


/-!
At a center where the actual ball maximum is differentiable, every active
point has that same gradient.  Strict subharmonicity and the proved Hopf
barrier then make the active point unique.  There is no assumed envelope
derivative formula or assumed uniqueness hypothesis.
-/
noncomputable section
open MeasureTheory Set Filter
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace

namespace HarmonicMeasure.Contact

theorem translated_point_mem_ball (d : ℕ) (r : ℝ) (x y z : Ambient d)
    (hx : x ∈ Metric.closedBall y r) : z + (x - y) ∈ Metric.closedBall z r := by
  simpa only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left] using hx

theorem ballMaximum_active_fderiv (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (r : ℝ) (hr : 0 ≤ r) (y x : Ambient d)
    (hx : x ∈ Metric.closedBall y r) (heq : v x = ballMaximum d v r y)
    (hQ : DifferentiableAt ℝ (ballMaximum d v r) y) :
    fderiv ℝ (ballMaximum d v r) y = fderiv ℝ v x := by
  have htrans : HasFDerivAt (fun z : Ambient d => v (z + (x - y))) (fderiv ℝ v x) y := by
    have hc := (hv.differentiable (by simp) (y + (x - y))).hasFDerivAt.comp y
      ((hasFDerivAt_id y).add_const (x - y))
    convert! hc using 1 <;> simp
  have hmin : IsLocalMin (fun z => ballMaximum d v r z - v (z + (x - y))) y := by
    change ∀ᶠ z in 𝓝 y, ballMaximum d v r y - v (y + (x - y)) ≤
      ballMaximum d v r z - v (z + (x - y))
    filter_upwards [] with z
    have hle := le_ballMaximum d v hv.continuous r hr z (z + (x - y))
      (translated_point_mem_ball d r x y z hx)
    simpa only [add_sub_cancel, heq, sub_self] using sub_nonneg.mpr hle
  have hzero := hmin.hasFDerivAt_eq_zero (hQ.hasFDerivAt.sub htrans)
  exact sub_eq_zero.mp hzero

theorem ballMaximum_active_gradient (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (r : ℝ) (hr : 0 ≤ r) (y x : Ambient d)
    (hx : x ∈ Metric.closedBall y r) (heq : v x = ballMaximum d v r y)
    (hQ : DifferentiableAt ℝ (ballMaximum d v r) y) :
    gradient (ballMaximum d v r) y = gradient v x := by
  apply (InnerProductSpace.toDual ℝ (Ambient d)).injective
  rw [toDual_gradient, toDual_gradient]
  exact ballMaximum_active_fderiv d v hv r hr y x hx heq hQ

theorem ballMaximum_active_point_formula (d : ℕ) (hd : 0 < d)
    (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) (r : ℝ) (hr : 0 < r)
    (y x : Ambient d) (hx : x ∈ Metric.closedBall y r)
    (heq : v x = ballMaximum d v r y)
    (htrace : ∀ z ∈ Metric.closedBall y r, 0 < hessianTrace v z)
    (hQ : DifferentiableAt ℝ (ballMaximum d v r) y) :
    x = y + r • unitGradient (gradient (ballMaximum d v r) y) := by
  have hm : IsMaxOn v (Metric.closedBall y r) x := by
    intro z hz
    rw [heq]
    exact le_ballMaximum d v hv.continuous r hr.le y z hz
  obtain ⟨hxS, hg, hout, hcenter⟩ := maximizer_is_genuine_contact d hd v hv r hr y x hx hm htrace
  have hgrad := ballMaximum_active_gradient d v hv r hr.le y x hx heq hQ
  rw [← hgrad] at hcenter
  exact (sub_eq_iff_eq_add).mp hcenter.symm

theorem ballMaximum_unique_maximizer_of_differentiable (d : ℕ) (hd : 0 < d)
    (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) (r : ℝ) (hr : 0 < r)
    (y : Ambient d) (htrace : ∀ z ∈ Metric.closedBall y r, 0 < hessianTrace v z)
    (hQ : DifferentiableAt ℝ (ballMaximum d v r) y) :
    ∃! x : Ambient d, x ∈ Metric.closedBall y r ∧ v x = ballMaximum d v r y := by
  obtain ⟨x, hx, heq, hm⟩ := ballMaximum_attained d v hv.continuous r hr.le y
  refine ⟨x, ⟨hx, heq⟩, ?_⟩
  intro z hz
  exact (ballMaximum_active_point_formula d hd v hv r hr y z hz.1 hz.2 htrace hQ).trans
    (ballMaximum_active_point_formula d hd v hv r hr y x hx heq htrace hQ).symm

end HarmonicMeasure.Contact

