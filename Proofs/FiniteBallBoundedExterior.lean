module

public import FiniteBallExterior

@[expose] public section


/-! Bounded finite-ball exteriors. A continuous radial clamp sends the full
exterior onto its intersection with a containing closed ball. Every hole is
strictly inside the containing ball, so the clamp preserves avoidance. -/
noncomputable section
open Set Metric
open scoped Topology
namespace HarmonicMeasure.Geometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def radialClamp (R : ℝ) (x : E) : E := (max 1 (‖x‖/R))⁻¹ • x

theorem radialClamp_eq_self {R : ℝ} (hR : 0<R) {x : E} (hx : ‖x‖≤R) :
    radialClamp R x=x := by
  simp [radialClamp,max_eq_left ((div_le_one hR).2 hx)]

theorem radialClamp_norm_of_le {R : ℝ} (hR : 0<R) {x : E} (hx : R≤‖x‖) :
    ‖radialClamp R x‖=R := by
  have hn : 0<‖x‖ := hR.trans_le hx
  rw [radialClamp,max_eq_right ((one_le_div hR).2 hx),norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (div_pos hn hR)),inv_div]
  exact div_mul_cancel₀ _ (ne_of_gt hn)

theorem radialClamp_norm_le {R : ℝ} (hR : 0<R) (x : E) : ‖radialClamp R x‖≤R := by
  by_cases hx : ‖x‖≤R
  · rwa [radialClamp_eq_self hR hx]
  · exact (radialClamp_norm_of_le hR (le_of_not_ge hx)).le

theorem continuous_radialClamp (R : ℝ) : Continuous (radialClamp R : E→E) := by
  unfold radialClamp
  apply Continuous.smul _ continuous_id
  apply (continuous_const.max (continuous_norm.div_const R)).inv₀
  intro x
  exact ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left 1 (‖x‖/R)))

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem radialClamp_preserves_ball_complement (c : I→E) (r : I→ℝ)
    {R : ℝ} (hR : 0<R) (hInside : ∀i,closedBall (c i) (r i)⊆ball (0 : E) R)
    {x : E} (hx : x∉⋃i,ball (c i) (r i)) :
    radialClamp R x∉⋃i,ball (c i) (r i) := by
  by_cases hn : ‖x‖≤R
  · rwa [radialClamp_eq_self hR hn]
  · have heq : ‖radialClamp R x‖=R := radialClamp_norm_of_le hR (le_of_not_ge hn)
    intro hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    have hb := mem_ball_zero_iff.mp (hInside i (ball_subset_closedBall hi))
    rw [heq] at hb
    exact lt_irrefl R hb

theorem radialClamp_image_ball_complement (c : I→E) (r : I→ℝ)
    {R : ℝ} (hR : 0<R) (hInside : ∀i,closedBall (c i) (r i)⊆ball (0 : E) R) :
    radialClamp R '' (⋃i,ball (c i) (r i))ᶜ =
      closedBall (0 : E) R∩(⋃i,ball (c i) (r i))ᶜ := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨mem_closedBall_zero_iff.mpr (radialClamp_norm_le hR x),
      radialClamp_preserves_ball_complement c r hR hInside hx⟩
  · intro hy
    exact ⟨y,hy.2,radialClamp_eq_self hR (mem_closedBall_zero_iff.mp hy.1)⟩

theorem isPathConnected_bounded_ball_exterior (hRank : 1<Module.rank ℝ E)
    (c : I→E) (r : I→ℝ) (hr : ∀i,0<r i)
    (hDisj : Pairwise (fun i j=>Disjoint (closedBall (c i) (r i))
      (closedBall (c j) (r j)))) {R : ℝ} (hR : 0<R)
    (hInside : ∀i,closedBall (c i) (r i)⊆ball (0 : E) R) :
    IsPathConnected (closedBall (0 : E) R∩(⋃i,ball (c i) (r i))ᶜ) := by
  have h := (isPathConnected_compl_iUnion_ball hRank c r hr hDisj).image
    (continuous_radialClamp R)
  rwa [radialClamp_image_ball_complement c r hR hInside] at h

theorem isPathConnected_euclidean_bounded_ball_exterior (d : ℕ) (hd : 2≤d)
    (c : I→EuclideanSpace ℝ (Fin d)) (r : I→ℝ) (hr : ∀i,0<r i)
    (hDisj : Pairwise (fun i j=>Disjoint (closedBall (c i) (r i))
      (closedBall (c j) (r j)))) {R : ℝ} (hR : 0<R)
    (hInside : ∀i,closedBall (c i) (r i)⊆ball (0 : EuclideanSpace ℝ (Fin d)) R) :
    IsPathConnected (closedBall (0 : EuclideanSpace ℝ (Fin d)) R∩
      (⋃i,ball (c i) (r i))ᶜ) := by
  apply isPathConnected_bounded_ball_exterior _ c r hr hDisj hR hInside
  exact Module.one_lt_rank_of_one_lt_finrank (by simpa using (show 1<d by omega))

end HarmonicMeasure.Geometry
