module

public import HeatGradientRadial

@[expose] public section


/-! Actual scaling and large-radius limit of the heat-gradient time coefficient.
The limit uses Mathlib's kernel-proved continuous improper-integral primitive,
not a desired gradient asymptotic or numerical execution. -/
noncomputable section
open Filter MeasureTheory Set Real
open scoped Topology
namespace HarmonicMeasure.Heat

theorem gradientRadialProfile_scale (a τ : ℝ) (hτ : 0≤τ) {r : ℝ} (hr : 0<r) :
    (r^2)^a*(∫ t in Ioi τ,gradientRadialProfile a r t)=
      ∫ s in Ioi (τ/r^2),gradientRadialProfile a 1 s := by
  have hp : 0<r^2 := sq_pos_of_pos hr
  have htrans (s : ℝ) (hs : 0<s) :
      gradientRadialProfile a r (r^2*s)=
        (r^2)^(-a-1)*gradientRadialProfile a 1 s := by
    have he : -(r^2/4)/(r^2*s)=-(1^2/4)/s := by
      field_simp
    unfold gradientRadialProfile
    rw [Real.mul_rpow hp.le hs.le,he]
    ring
  have hchange := integral_comp_mul_left_Ioi' (gradientRadialProfile a r)
    (τ/r^2) hp
  rw [mul_div_cancel₀ _ (ne_of_gt hp)] at hchange
  have heq : (∫ s in Ioi (τ/r^2),gradientRadialProfile a r (r^2*s))=
      (r^2)^(-a-1)*(∫ s in Ioi (τ/r^2),gradientRadialProfile a 1 s) := by
    rw [←integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi (fun s hs => htrans s (lt_of_le_of_lt (div_nonneg hτ hp.le) hs))
  rw [smul_eq_mul,heq] at hchange
  have hc : (r^2)^a*(r^2)*(r^2)^(-a-1)=1 := by
    have hadd := Real.rpow_add hp a 1
    simp only [Real.rpow_one] at hadd
    rw [←hadd,←Real.rpow_add hp]
    norm_num
  rw [←hchange]
  calc
    _ = ((r^2)^a*(r^2)*(r^2)^(-a-1))*
        (∫ s in Ioi (τ/r^2),gradientRadialProfile a 1 s) := by ring
    _ = _ := by rw [hc,one_mul]

theorem gradientRadialProfile_limit (a : ℝ) (ha : 0<a) {τ : ℝ} (hτ : 0≤τ) :
    Tendsto (fun r : ℝ => (r^2)^a*(∫ t in Ioi τ,gradientRadialProfile a r t))
      atTop (𝓝 (((1 : ℝ)/4)^(-a)*Real.Gamma a)) := by
  have hp : Tendsto (fun r : ℝ => r^2) atTop atTop :=
    tendsto_pow_atTop (by norm_num : (2 : ℕ)≠0)
  have hz : Tendsto (fun r : ℝ => τ/r^2) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using
      (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hp) :
        Tendsto (fun r : ℝ => τ*(r^2)⁻¹) atTop (𝓝 (τ*0)))
  have hw : Tendsto (fun r : ℝ => τ/r^2) atTop (𝓝[Ici 0] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz,Eventually.of_forall (fun r =>
      div_nonneg hτ (sq_nonneg r))⟩
  have hi := gradientRadialProfile_integrable a ha (r:=1) (by norm_num)
  have ht := hi.continuousWithinAt_Ici_primitive_Ioi.tendsto.comp hw
  rw [gradientRadialProfile_integral a ha (r:=1) (by norm_num)] at ht
  norm_num only [one_pow] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact (gradientRadialProfile_scale a τ hτ hr).symm

end HarmonicMeasure.Heat
