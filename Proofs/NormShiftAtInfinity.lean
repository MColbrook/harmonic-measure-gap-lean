module

public import EuclideanHeatKernel
public import Mathlib.Order.Filter.Prod
public import Mathlib.Tactic

@[expose] public section


/-! Uniform geometric limits when a bounded source point is subtracted from
an observation point escaping to infinity. The bounded source may vary. -/
noncomputable section
open Filter Set Metric
open scoped Topology
namespace HarmonicMeasure.Heat
open HarmonicMeasure.Reduction

theorem norm_shift_ratio_at_infinity (d : ℕ) {B : ℝ} (_hB : 0≤B) :
    Tendsto (fun p : Ambient d × Ambient d => ‖p.1-p.2‖/‖p.1‖)
      ((cocompact (Ambient d)) ×ˢ (𝓟 (closedBall 0 B))) (𝓝 1) := by
  let l := (cocompact (Ambient d)) ×ˢ (𝓟 (closedBall (0 : Ambient d) B))
  have hr : Tendsto (fun p : Ambient d × Ambient d => ‖p.1‖) l atTop :=
    tendsto_norm_cocompact_atTop.comp tendsto_fst
  have hy : ∀ᶠ p : Ambient d × Ambient d in l, ‖p.2‖≤B := by
    rw [eventually_prod_principal_iff]
    exact Eventually.of_forall fun _ y hy => mem_closedBall_zero_iff.mp hy
  have hz : Tendsto (fun p : Ambient d × Ambient d => B/‖p.1‖) l (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using
      (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hr) :
        Tendsto (fun p : Ambient d × Ambient d => B*‖p.1‖⁻¹) l (𝓝 (B*0)))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hr.eventually (eventually_gt_atTop 0),hy,
    (tendsto_order.mp hz).2 ε hε] with p hp hpy hsmall
  have hnorm : |‖p.1-p.2‖-‖p.1‖|≤B := by
    have h := abs_norm_sub_norm_le (p.1-p.2) p.1
    have he : (p.1-p.2)-p.1= -p.2 := by abel
    rw [he,norm_neg] at h
    exact h.trans hpy
  rw [Real.dist_eq]
  calc
    |‖p.1-p.2‖/‖p.1‖-1| = |(‖p.1-p.2‖-‖p.1‖)/‖p.1‖| := by
      congr 1
      field_simp
    _ = |‖p.1-p.2‖-‖p.1‖|/‖p.1‖ := by rw [abs_div,abs_of_pos hp]
    _ ≤ B/‖p.1‖ := div_le_div_of_nonneg_right hnorm hp.le
    _ < ε := hsmall

theorem norm_shift_at_infinity (d : ℕ) (B : ℝ) :
    Tendsto (fun p : Ambient d × Ambient d => ‖p.1-p.2‖)
      ((cocompact (Ambient d)) ×ˢ (𝓟 (closedBall 0 B))) atTop := by
  let l := (cocompact (Ambient d)) ×ˢ (𝓟 (closedBall (0 : Ambient d) B))
  have hr : Tendsto (fun p : Ambient d × Ambient d => ‖p.1‖) l atTop :=
    tendsto_norm_cocompact_atTop.comp tendsto_fst
  have hy : ∀ᶠ p : Ambient d × Ambient d in l, ‖p.2‖≤B := by
    rw [eventually_prod_principal_iff]
    exact Eventually.of_forall fun _ y hy => mem_closedBall_zero_iff.mp hy
  apply Filter.tendsto_atTop.mpr
  intro M
  filter_upwards [hr.eventually (eventually_ge_atTop (M+B)),hy] with p hp hpy
  have h := norm_add_le (p.1-p.2) p.2
  rw [sub_add_cancel] at h
  linarith

end HarmonicMeasure.Heat
