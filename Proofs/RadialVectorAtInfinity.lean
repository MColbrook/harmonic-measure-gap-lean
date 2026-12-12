module

public import NormShiftAtInfinity

@[expose] public section


/-! Uniform far-field expansion of a radial vector kernel under bounded shifts.
This generic bridge is applied below to the proved actual heat coefficient. -/
noncomputable section
open Filter Set Metric
open scoped Topology
namespace HarmonicMeasure.Heat
open HarmonicMeasure.Reduction

theorem radial_vector_bounded_shift_limit (d : ℕ) (hd : 1≤d)
    {B : ℝ} (hB : 0≤B) (c : ℝ → ℝ) (k : ℝ)
    (hc : Tendsto (fun r : ℝ => r^d*c r) atTop (𝓝 k)) :
    Tendsto (fun p : Ambient d × Ambient d =>
      ‖‖p.1‖^(d-1) • (c ‖p.1-p.2‖ • (p.1-p.2)) -
        k • (‖p.1‖⁻¹ • p.1)‖)
      ((cocompact (Ambient d)) ×ˢ (𝓟 (closedBall 0 B))) (𝓝 0) := by
  let l := (cocompact (Ambient d)) ×ˢ (𝓟 (closedBall (0 : Ambient d) B))
  let A (p : Ambient d × Ambient d) := ‖p.1‖^d*c ‖p.1-p.2‖
  have hr : Tendsto (fun p : Ambient d × Ambient d => ‖p.1‖) l atTop :=
    tendsto_norm_cocompact_atTop.comp tendsto_fst
  have hs := norm_shift_at_infinity d B
  have hRatio : Tendsto (fun p : Ambient d × Ambient d => ‖p.1‖/‖p.1-p.2‖)
      l (𝓝 1) := by
    simpa only [inv_div,inv_one] using
      (norm_shift_ratio_at_infinity d hB).inv₀ (one_ne_zero : (1 : ℝ)≠0)
  have hA : Tendsto A l (𝓝 k) := by
    have h := (hRatio.pow d).mul (hc.comp hs)
    simp only [one_pow,one_mul] at h
    apply h.congr'
    filter_upwards [hs.eventually (eventually_gt_atTop 0)] with p hp
    dsimp [A]
    rw [div_pow]
    field_simp [ne_of_gt hp]
  have hDiv : Tendsto (fun p : Ambient d × Ambient d => A p/‖p.1‖) l (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using
      hA.mul (tendsto_inv_atTop_zero.comp hr)
  have hy : ∀ᶠ p : Ambient d × Ambient d in l, ‖p.2‖≤B := by
    rw [eventually_prod_principal_iff]
    exact Eventually.of_forall fun _ y hy => mem_closedBall_zero_iff.mp hy
  have hb : ∀ᶠ p : Ambient d × Ambient d in l,
      ‖‖p.1‖^(d-1) • (c ‖p.1-p.2‖ • (p.1-p.2))-
        k • (‖p.1‖⁻¹ • p.1)‖ ≤ |A p-k|+|A p/‖p.1‖| *B := by
    filter_upwards [hr.eventually (eventually_gt_atTop 0),hy] with p hp hpy
    have hpow : ‖p.1‖^(d-1)*‖p.1‖=‖p.1‖^d := by
      rw [←pow_succ,Nat.sub_add_cancel hd]
    have hcoef : ‖p.1‖^(d-1)*c ‖p.1-p.2‖=A p/‖p.1‖ := by
      dsimp [A]
      field_simp [ne_of_gt hp]
      calc
        _ = c ‖p.1-p.2‖*(‖p.1‖^(d-1)*‖p.1‖) := by ring
        _ = _ := by rw [hpow]
    have he : ‖p.1‖^(d-1) • (c ‖p.1-p.2‖ • (p.1-p.2))-
        k • (‖p.1‖⁻¹ • p.1) =
        (A p-k) • (‖p.1‖⁻¹ • p.1)-(A p/‖p.1‖) • p.2 := by
      simp only [smul_sub,smul_smul]
      rw [hcoef]
      simp only [div_eq_mul_inv]
      module
    have hu : ‖‖p.1‖⁻¹ • p.1‖=1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
    rw [he]
    calc
      _ ≤ ‖(A p-k) • (‖p.1‖⁻¹ • p.1)‖+‖(A p/‖p.1‖) • p.2‖ := norm_sub_le _ _
      _ = |A p-k|+|A p/‖p.1‖| *‖p.2‖ := by
        rw [norm_smul,hu,mul_one,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have hz : Tendsto (fun p : Ambient d × Ambient d => |A p-k|+|A p/‖p.1‖| *B)
      l (𝓝 0) := by
    simpa only [sub_self,abs_zero,zero_mul,zero_add] using
      ((hA.sub_const k).abs.add (hDiv.abs.mul_const B))
  exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) hb hz

end HarmonicMeasure.Heat
