module

public import ObstacleClipEnergy

@[expose] public section

set_option backward.privateInPublic true


/-!
# Actual convergence to a homogeneous capacity minimum

The existing genuine Lp midpoint deficit and the proved Sobolev inverse bound
are used on the actual obstacle closure. Thus an actual minimizing sequence
converges to its actual minimum, rather than a convergence or compactness
claim being included as a new field.
-/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff

namespace HarmonicMeasure.Potential
open BMCompactPDE

private instance instDirichletExponentFact : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem tendsto_minimum_of_bounded_midpoint_gap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) {f : E → ℝ} {w : E}
    (hw : w ∈ S) (hm : ∀ z ∈ S, f w ≤ f z)
    (hgap : ∀ R ε : ℝ, 0 < ε → ∃ κ : ℝ, 0 < κ ∧
      ∀ x ∈ S, ∀ y ∈ S, ‖x‖ ≤ R → ‖y‖ ≤ R → ε ≤ ‖x - y‖ →
        f ((1/2 : ℝ) • x + (1/2 : ℝ) • y) ≤ (f x + f y)/2 - κ)
    {z : ℕ → E} (hz : ∀ n, z n ∈ S)
    (hbound : ∃ R : ℝ, ‖w‖ ≤ R ∧ ∀ᶠ n : ℕ in atTop, ‖z n‖ ≤ R)
    (hlim : Tendsto (fun n => f (z n)) atTop (𝓝 (f w))) :
    Tendsto z atTop (𝓝 w) := by
  obtain ⟨R, hwR, hzR⟩ := hbound
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨κ, hκ, hdeficit⟩ := hgap R ε hε
  have hnear := hlim.eventually (gt_mem_nhds (lt_add_of_pos_right (f w) hκ))
  filter_upwards [hnear, hzR] with n hn hnR
  rw [dist_eq_norm]
  by_contra hnot
  have hsep : ε ≤ ‖w - z n‖ := by simpa only [norm_sub_rev] using le_of_not_gt hnot
  have hmidmem := hS hw (hz n) (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) + 1/2 = 1)
  have hmin := hm _ hmidmem
  have hdef := hdeficit w hw (z n) (hz n) hwR hnR hsep
  linarith

variable {d : ℕ} (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)]

/-- This is the actual graph-norm midpoint estimate, obtained from the
attributed port's actual L2 deficit and actual global Sobolev inverse. -/
theorem dirichletCapacity_bounded_midpoint_gap
    (hd : 3 ≤ d) (hq : q = (d : ℝ) * 2 / ((d : ℝ) - 2))
    (K : Set (FluxSpace d)) :
    ∀ R ε : ℝ, 0 < ε → ∃ κ : ℝ, 0 < κ ∧
      ∀ x ∈ exteriorCapacityClass 2 q K, ∀ y ∈ exteriorCapacityClass 2 q K,
        ‖x‖ ≤ R → ‖y‖ ≤ R → ε ≤ ‖x - y‖ →
          ‖((1/2 : ℝ) • x + (1/2 : ℝ) • y).1.2‖ ^ (2 : ℝ) ≤
            (‖x.1.2‖ ^ (2 : ℝ) + ‖y.1.2‖ ^ (2 : ℝ))/2 - κ := by
  let : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩
  have hpd : (2 : ℝ) < d := by exact_mod_cast (by omega : 2 < d)
  obtain ⟨A, hA⟩ := exists_exteriorHomogeneousGradient_antilipschitz 2 q (by norm_num) hpd hq
  let C : ℝ := (A : ℝ) + 1
  have hC : 0 < C := by dsimp [C]; positivity
  intro R ε hε
  obtain ⟨κ, hκ, hfield⟩ := BMCompactBanach.lp_bounded_midpoint_gap
    (E := FluxSpace d) (μ := (volume : Measure (FluxSpace d)))
      (by norm_num : 1 < (2 : ℝ)) R (ε/C) (div_pos hε hC)
  refine ⟨κ, hκ, ?_⟩
  intro x _ y _ hx hy hxy
  have ha : ‖x - y‖ ≤ (A : ℝ) * ‖x.1.2 - y.1.2‖ := by
    have hh := hA.le_mul_dist x y
    simp only [dist_eq_norm] at hh
    change ‖x - y‖ ≤ (A : ℝ) * ‖x.1.2 - y.1.2‖ at hh
    exact hh
  have he : ε ≤ C * ‖x.1.2 - y.1.2‖ :=
    hxy.trans (ha.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg _)))
  have hsep : ε/C ≤ ‖x.1.2 - y.1.2‖ :=
    (div_le_iff₀ hC).mpr (by simpa only [mul_comm] using he)
  have hFx : ‖x.1.2‖ ≤ R := (le_max_right ‖x.1.1‖ ‖x.1.2‖).trans hx
  have hFy : ‖y.1.2‖ ≤ R := (le_max_right ‖y.1.1‖ ‖y.1.2‖).trans hy
  have hh := hfield x.1.2 y.1.2 hFx hFy hsep
  have heq : ((1/2 : ℝ) • x + (1/2 : ℝ) • y).1.2 =
      (1/2 : ℝ) • (x.1.2 + y.1.2) := by
    change (1/2 : ℝ) • x.1.2 + (1/2 : ℝ) • y.1.2 = _
    rw [smul_add]
  rw [heq]
  linarith only [hh]

theorem dirichletCapacity_minimizingSequence_tendsto
    (hd : 3 ≤ d) (hq : q = (d : ℝ) * 2 / ((d : ℝ) - 2))
    {K : Set (FluxSpace d)} {w : exteriorHomogeneousGraph 2 q d}
    (hw : w ∈ exteriorCapacityClass 2 q K)
    (hm : ∀ z ∈ exteriorCapacityClass 2 q K, ‖w.1.2‖ ^ (2 : ℝ) ≤ ‖z.1.2‖ ^ (2 : ℝ))
    {z : ℕ → exteriorHomogeneousGraph 2 q d}
    (hz : ∀ n, z n ∈ exteriorCapacityClass 2 q K)
    (hlim : Tendsto (fun n => ‖(z n).1.2‖ ^ (2 : ℝ)) atTop (𝓝 (‖w.1.2‖ ^ (2 : ℝ)))) :
    Tendsto z atTop (𝓝 w) := by
  let : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩
  have hpd : (2 : ℝ) < d := by exact_mod_cast (by omega : 2 < d)
  obtain ⟨A, hA⟩ := exists_exteriorHomogeneousGradient_antilipschitz 2 q (by norm_num) hpd hq
  let C : ℝ := (A : ℝ) + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hinv (v : exteriorHomogeneousGraph 2 q d) : ‖v‖ ≤ C * ‖v.1.2‖ := by
    have hh : ‖v‖ ≤ (A : ℝ) * ‖v.1.2‖ := by
      have h := hA.le_mul_dist v 0
      simp only [dist_eq_norm, map_zero, sub_zero] at h
      change ‖v‖ ≤ (A : ℝ) * ‖v.1.2‖ at h
      exact h
    exact hh.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg _))
  have hnear := hlim.eventually (gt_mem_nhds (lt_add_of_pos_right (‖w.1.2‖ ^ (2 : ℝ)) zero_lt_one))
  have hbound : ∃ R : ℝ, ‖w‖ ≤ R ∧ ∀ᶠ n : ℕ in atTop, ‖z n‖ ≤ R := by
    refine ⟨max ‖w‖ (C * (‖w.1.2‖ ^ (2 : ℝ) + 2)), le_max_left _ _, ?_⟩
    filter_upwards [hnear] with n hn
    have hs : ‖(z n).1.2‖ ≤ ‖(z n).1.2‖ ^ (2 : ℝ) + 1 := by
      rw [Real.rpow_two]
      nlinarith [sq_nonneg (‖(z n).1.2‖ - 1)]
    exact (hinv (z n)).trans ((mul_le_mul_of_nonneg_left (by linarith :
      ‖(z n).1.2‖ ≤ ‖w.1.2‖ ^ (2 : ℝ) + 2) hC.le).trans (le_max_right _ _))
  exact tendsto_minimum_of_bounded_midpoint_gap
    (f := fun a : exteriorHomogeneousGraph 2 q d => ‖a.1.2‖ ^ (2 : ℝ))
    (convex_exteriorCapacityClass 2 q K)
    hw hm (dirichletCapacity_bounded_midpoint_gap q hd hq K) hz hbound hlim

end HarmonicMeasure.Potential

