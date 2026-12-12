module

public import HeatGradientConstant
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section


/-! Exact expanding-ball shell limit. The polynomial identity is the finite
geometric-sum identity; actual Euclidean volumes use Mathlib Haar scaling and
actual unit-sphere area, with no desired volume limit supplied. -/
noncomputable section
open Filter MeasureTheory Set Real Metric
open scoped Topology
namespace HarmonicMeasure.Heat
open HarmonicMeasure.Reduction

theorem power_scaled_shell_ratio_limit (d : ℕ) (hd : 1≤d)
    (k : ℝ → ℝ) (L : ℝ)
    (hlim : Tendsto (fun R : ℝ => R^(d-1)*k R) atTop (𝓝 L)) :
    Tendsto (fun R : ℝ => k R/R) atTop (𝓝 0) := by
  have hp : Tendsto (fun R : ℝ => R^d) atTop atTop :=
    tendsto_pow_atTop (by omega : d≠0)
  have h := hlim.mul (tendsto_inv_atTop_zero.comp hp)
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hpow : R^(d-1)*R=R^d := by rw [←pow_succ,Nat.sub_add_cancel hd]
  change (R^(d-1)*k R)/R^d=k R/R
  rw [←hpow]
  field_simp [ne_of_gt hR]

theorem power_shell_difference_limit (d : ℕ) (hd : 1≤d)
    (k : ℝ → ℝ) (L : ℝ)
    (hlim : Tendsto (fun R : ℝ => R^(d-1)*k R) atTop (𝓝 L)) :
    Tendsto (fun R : ℝ => R^d-(R-k R)^d) atTop (𝓝 ((d : ℝ)*L)) := by
  have hratio := power_scaled_shell_ratio_limit d hd k L hlim
  have hbase : Tendsto (fun R : ℝ => 1-k R/R) atTop (𝓝 1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds.sub hratio : Tendsto (fun R : ℝ => 1-k R/R) atTop (𝓝 (1-0)))
  have hsum : Tendsto (fun R : ℝ => ∑ i ∈ Finset.range d,(1-k R/R)^i)
      atTop (𝓝 (d : ℝ)) := by
    have h := tendsto_finsetSum (Finset.range d) (fun i _hi => hbase.pow i)
    simpa only [one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] using h
  have h := hlim.mul hsum
  rw [mul_comm L (d : ℝ)] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hpow : R^(d-1)*R=R^d := by rw [←pow_succ,Nat.sub_add_cancel hd]
  have hgeom : 1-(1-k R/R)^d=(k R/R)*
      (∑ i ∈ Finset.range d,(1-k R/R)^i) := by
    have hh := geom_sum_mul_neg (1-k R/R) d
    have he : 1-(1-k R/R)=k R/R := by ring
    rw [he] at hh
    simpa only [mul_comm] using hh.symm
  have he : R-k R=R*(1-k R/R) := by field_simp [ne_of_gt hR]
  symm
  calc
    _ = R^d*(1-(1-k R/R)^d) := by rw [he,mul_pow];ring
    _ = R^d*((k R/R)*(∑ i ∈ Finset.range d,(1-k R/R)^i)) := by rw [hgeom]
    _ = _ := by rw [←hpow];field_simp [ne_of_gt hR]

theorem ball_shell_volume_limit (d : ℕ) [NeZero d] (hd : 1≤d)
    (k : ℝ → ℝ) (L : ℝ)
    (hlim : Tendsto (fun R : ℝ => R^(d-1)*k R) atTop (𝓝 L)) :
    Tendsto (fun R : ℝ => volume.real (ball (0 : Ambient d) R)-
      volume.real (ball (0 : Ambient d) (R-k R))) atTop
      (𝓝 (newtonianSphereArea d*L)) := by
  have hratio := power_scaled_shell_ratio_limit d hd k L hlim
  have hinner : ∀ᶠ R : ℝ in atTop,0<R-k R := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),(tendsto_order.mp hratio).2 1 (by norm_num)]
      with R hR hsmall
    have h := (div_lt_one hR).mp hsmall
    linarith
  have hVol (R : ℝ) (hR : 0<R) :
      volume.real (ball (0 : Ambient d) R)=R^d*volume.real (ball (0 : Ambient d) 1) := by
    rw [Measure.real_def,Measure.addHaar_ball_of_pos volume (0 : Ambient d) hR]
    simp only [ENNReal.toReal_mul,finrank_euclideanSpace_fin,
      ENNReal.toReal_ofReal (pow_nonneg hR.le d),Measure.real_def]
  have hArea : newtonianSphereArea d=(d : ℝ)*volume.real (ball (0 : Ambient d) 1) := by
    unfold newtonianSphereArea
    rw [Measure.toSphere_real_apply_univ]
    simp only [finrank_euclideanSpace_fin]
  have h := (power_shell_difference_limit d hd k L hlim).const_mul
    (volume.real (ball (0 : Ambient d) 1))
  have htarget : volume.real (ball (0 : Ambient d) 1)*((d : ℝ)*L)=
      newtonianSphereArea d*L := by rw [hArea];ring
  rw [htarget] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ),hinner] with R hR hi
  rw [hVol R hR,hVol (R-k R) hi]
  ring

end HarmonicMeasure.Heat
