module

public import HarmonicMeasure.ContactGeometry.ContactBarrier
public import HarmonicMeasure.ContactGeometry.ContactNormal

@[expose] public section


/-!
Elementary quadratic Hopf barrier for a genuine ball maximum. Strictly
positive trace of the actual Hessian on the compact ball provides a positive
minimum; subtracting a sufficiently small quadratic preserves strict
subharmonicity. The proved maximum principle, followed by the inward segment
derivative, gives nonzero outward gradient. No Hopf lemma is assumed.
-/
noncomputable section
open MeasureTheory Set Filter
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace

namespace HarmonicMeasure.Contact

theorem exists_positive_quadratic_barrier (d : ℕ) (hd : 0 < d)
    (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) (r : ℝ) (hr : 0 < r)
    (y x : Ambient d) (hmax : IsMaxOn v (Metric.closedBall y r) x)
    (htrace : ∀ z ∈ Metric.closedBall y r, 0 < hessianTrace v z) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ Metric.closedBall y r,
      quadraticBarrier d v r y ε z ≤ v x := by
  have hne : (Metric.closedBall y r).Nonempty := ⟨y, Metric.mem_closedBall_self hr.le⟩
  obtain ⟨a, ha, hmin⟩ := (isCompact_closedBall y r).exists_isMinOn hne
    (smooth_hessianTrace_continuous d v hv).continuousOn
  let δ := hessianTrace v a
  have hδ : 0 < δ := htrace a ha
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  let ε : ℝ := δ / (4 * (d : ℝ))
  have hε : 0 < ε := div_pos hδ (by positivity)
  have hεeq : (4 * (d : ℝ)) * ε = δ := by
    dsimp [ε]
    field_simp [hdR.ne']
  have hw : ContDiff ℝ ∞ (quadraticBarrier d v r y ε) := quadraticBarrier_smooth d v hv r y ε
  have hwtrace : ∀ z ∈ Metric.ball y r, 0 < hessianTrace (quadraticBarrier d v r y ε) z := by
    intro z hz
    have hlow : δ ≤ hessianTrace v z := hmin (Metric.ball_subset_closedBall hz)
    rw [quadraticBarrier_trace d v hv r y ε z]
    nlinarith
  obtain ⟨p, hp, hpQ, hpmax⟩ := ballMaximum_boundary_attained d _ hw r hr y hwtrace
  refine ⟨ε, hε, ?_⟩
  intro z hz
  calc
    quadraticBarrier d v r y ε z ≤ quadraticBarrier d v r y ε p := hpmax hz
    _ = v p := quadraticBarrier_eq_on_sphere d v r y ε p hp
    _ ≤ v x := hmax (Metric.sphere_subset_closedBall hp)

theorem maximizer_hopf_lower_bound (d : ℕ) (hd : 0 < d)
    (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) (r : ℝ) (hr : 0 < r)
    (y x : Ambient d) (hx : x ∈ Metric.closedBall y r)
    (hmax : IsMaxOn v (Metric.closedBall y r) x)
    (htrace : ∀ z ∈ Metric.closedBall y r, 0 < hessianTrace v z) :
    ∃ ε : ℝ, 0 < ε ∧ 2 * ε * r ^ 2 ≤ inner ℝ (gradient v x) (x - y) := by
  have hxS := maximizer_on_sphere_of_positive_trace d v hv r y x hx hmax
    (fun z hz => htrace z (Metric.ball_subset_closedBall hz))
  have hxy : ‖x - y‖ = r := by simpa only [dist_eq_norm] using Metric.mem_sphere.mp hxS
  obtain ⟨ε, hε, hbound⟩ := exists_positive_quadratic_barrier d hd v hv r hr y x hmax htrace
  have hw := quadraticBarrier_smooth d v hv r y ε
  have hmaxw : IsMaxOn (quadraticBarrier d v r y ε) (Metric.closedBall y r) x := by
    intro z hz
    rw [quadraticBarrier_eq_on_sphere d v r y ε x hxS]
    exact hbound z hz
  have hdir := ball_max_directional_nonpos d _ hw r y x hx hmaxw y
    (Metric.mem_closedBall_self hr.le)
  have hneg : y - x = -(x - y) := by abel
  have hcalc : inner ℝ (gradient (quadraticBarrier d v r y ε) x) (y - x) =
      -inner ℝ (gradient v x) (x - y) + 2 * ε * r ^ 2 := by
    rw [quadraticBarrier_gradient d v hv r y ε x, hneg, inner_neg_right,
      inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hxy]
    simp <;> ring
  rw [hcalc] at hdir
  exact ⟨ε, hε, by linarith⟩

theorem maximizer_gradient_ne_zero (d : ℕ) (hd : 0 < d)
    (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) (r : ℝ) (hr : 0 < r)
    (y x : Ambient d) (hx : x ∈ Metric.closedBall y r)
    (hmax : IsMaxOn v (Metric.closedBall y r) x)
    (htrace : ∀ z ∈ Metric.closedBall y r, 0 < hessianTrace v z) :
    gradient v x ≠ 0 := by
  obtain ⟨ε, hε, hbound⟩ := maximizer_hopf_lower_bound d hd v hv r hr y x hx hmax htrace
  intro hg
  rw [hg, inner_zero_left] at hbound
  have hp : 0 < 2 * ε * r ^ 2 := by positivity
  linarith

theorem maximizer_is_genuine_contact (d : ℕ) (hd : 0 < d)
    (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) (r : ℝ) (hr : 0 < r)
    (y x : Ambient d) (hx : x ∈ Metric.closedBall y r)
    (hmax : IsMaxOn v (Metric.closedBall y r) x)
    (htrace : ∀ z ∈ Metric.closedBall y r, 0 < hessianTrace v z) :
    x ∈ Metric.sphere y r ∧ 0 < ‖gradient v x‖ ∧
      0 < inner ℝ (gradient v x) (r⁻¹ • (x - y)) ∧
      y = x - r • unitGradient (gradient v x) := by
  have hxS := maximizer_on_sphere_of_positive_trace d v hv r y x hx hmax
    (fun z hz => htrace z (Metric.ball_subset_closedBall hz))
  have hg := maximizer_gradient_ne_zero d hd v hv r hr y x hx hmax htrace
  obtain ⟨ε, hε, hbound⟩ := maximizer_hopf_lower_bound d hd v hv r hr y x hx hmax htrace
  have hin : 0 < inner ℝ (gradient v x) (x - y) := lt_of_lt_of_le (by positivity) hbound
  refine ⟨hxS, norm_pos_iff.mpr hg, ?_, ?_⟩
  · rw [inner_smul_right]
    exact mul_pos (inv_pos.mpr hr) hin
  · exact ball_max_center_eq_of_gradient_ne_zero d v hv r hr y x hxS hmax hg

theorem ballMaximum_has_genuine_contact (d : ℕ) (hd : 0 < d)
    (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) (r : ℝ) (hr : 0 < r)
    (y : Ambient d)
    (htrace : ∀ z ∈ Metric.closedBall y r, 0 < hessianTrace v z) :
    ∃ x ∈ Metric.sphere y r, v x = ballMaximum d v r y ∧
      0 < ‖gradient v x‖ ∧ y = x - r • unitGradient (gradient v x) := by
  obtain ⟨x, hx, heq, hmax⟩ := ballMaximum_attained d v hv.continuous r hr.le y
  obtain ⟨hxS, hg, hout, hcenter⟩ := maximizer_is_genuine_contact d hd v hv r hr y x hx hmax htrace
  exact ⟨x, hxS, heq, hg, hcenter⟩

end HarmonicMeasure.Contact

