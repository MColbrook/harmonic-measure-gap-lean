module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section


/-!
# Discrete genuine scales versus continuous logarithmic radius

This module proves the interpolation step needed when symbolic cylinder sizes
are actual products of finitely many positive contraction ratios. It does not
assume a log-scale comparison or an exact-dimensionality conclusion. No
invariant measure, entropy formula, or paper main theorem is asserted here.
-/
noncomputable section
open Filter Set
open scoped Topology
namespace HarmonicMeasure

/-- Actual positive decreasing scales with a fixed positive lower adjacent ratio. -/
structure GeometricScales where
  radius : ℕ → ℝ
  pos : ∀ n, 0 < radius n
  antitone : Antitone radius
  tendsto_zero : Tendsto radius atTop (𝓝 0)
  lowerRatio : ℝ
  lower_pos : 0 < lowerRatio
  step_lower : ∀ n, lowerRatio*radius n ≤ radius (n+1)


/-- Fixed positive multiplicative bounds do not change a logarithmic scale. -/
theorem tendsto_log_ratio_of_scaled_bounds (f : ℝ → ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hbound : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), a*r ≤ f r ∧ f r ≤ b*r) :
    Tendsto (fun r : ℝ => Real.log (f r)/Real.log r) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hinv : Tendsto (fun r : ℝ => (Real.log r)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero
  have hlim (c : ℝ) : Tendsto (fun r : ℝ => 1+Real.log c/Real.log r)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hterm : Tendsto (fun r : ℝ => Real.log c/Real.log r)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul (Real.log c)
    simpa only [add_zero] using hterm.const_add 1
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0 : ℝ)<1))
  have he : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      1+Real.log b/Real.log r ≤ Real.log (f r)/Real.log r ∧
      Real.log (f r)/Real.log r ≤ 1+Real.log a/Real.log r := by
    filter_upwards [hpos, hsmall, hbound] with r hr hr1 hB
    have hf : 0 < f r := (mul_pos ha hr).trans_le hB.1
    have hl := Real.log_le_log (mul_pos ha hr) hB.1
    have hu := Real.log_le_log hf hB.2
    rw [Real.log_mul ha.ne' hr.ne'] at hl
    rw [Real.log_mul hb.ne' hr.ne'] at hu
    have hlogr := Real.log_neg hr hr1
    have h0 := mul_inv_cancel₀ hlogr.ne
    have hml := mul_le_mul_of_nonpos_right hl (inv_nonpos.mpr hlogr.le)
    have hmu := mul_le_mul_of_nonpos_right hu (inv_nonpos.mpr hlogr.le)
    simp only [div_eq_mul_inv]
    constructor <;> nlinarith [hml, hmu, h0]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim b) (hlim a)
    (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)

namespace GeometricScales
variable (S : GeometricScales)

theorem exists_radius_lt (r : ℝ) (hr : 0 < r) : ∃ n : ℕ, S.radius n < r :=
  (S.tendsto_zero.eventually (gt_mem_nhds hr)).exists

/-- First genuine scale strictly below the requested positive radius. -/
def index (r : ℝ) : ℕ := if h : 0 < r then Nat.find (S.exists_radius_lt r h) else 0

theorem radius_index_lt (r : ℝ) (hr : 0 < r) : S.radius (S.index r) < r := by
  simp only [index, dite_eq_left hr]
  exact Nat.find_spec (S.exists_radius_lt r hr)

theorem le_radius_of_lt_index (r : ℝ) (hr : 0 < r) (k : ℕ) (hk : k < S.index r) :
    r ≤ S.radius k := by
  apply le_of_not_gt
  apply Nat.find_min (S.exists_radius_lt r hr)
  simpa only [index, dite_eq_left hr] using hk

theorem index_pos (r : ℝ) (hr : 0 < r) (hr0 : r ≤ S.radius 0) : 0 < S.index r := by
  apply Nat.pos_of_ne_zero
  intro hz
  have h := S.radius_index_lt r hr
  rw [hz] at h
  exact not_lt_of_ge hr0 h

theorem radius_index_bounds (r : ℝ) (hr : 0 < r) (hr0 : r ≤ S.radius 0) :
    S.lowerRatio*r ≤ S.radius (S.index r) ∧ S.radius (S.index r) < r := by
  refine ⟨?_, S.radius_index_lt r hr⟩
  have hn := S.index_pos r hr hr0
  have hprev : r ≤ S.radius (S.index r - 1) :=
    S.le_radius_of_lt_index r hr _ (Nat.sub_lt hn (by omega))
  have hs := S.step_lower (S.index r - 1)
  rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hn)] at hs
  exact (mul_le_mul_of_nonneg_left hprev S.lower_pos.le).trans hs

theorem index_tendsto_atTop : Tendsto S.index (𝓝[>] (0 : ℝ)) atTop := by
  rw [Filter.tendsto_atTop]
  intro N
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r < S.radius N :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (S.pos N))
  filter_upwards [hpos, hsmall] with r hr hR
  by_contra hn
  have hidx : S.index r < N := lt_of_not_ge hn
  have hmono := S.antitone hidx.le
  have hlt := S.radius_index_lt r hr
  linarith

/-- Bounded adjacent contractions make the chosen scale logarithmically
indistinguishable from the actual radius. -/
theorem log_radius_index_ratio_tendsto :
    Tendsto (fun r : ℝ => Real.log (S.radius (S.index r)) / Real.log r)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hinv : Tendsto (fun r : ℝ => (Real.log r)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero
  have hterm : Tendsto (fun r : ℝ => Real.log S.lowerRatio / Real.log r)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul (Real.log S.lowerRatio)
  have hupper : Tendsto (fun r : ℝ => 1 + Real.log S.lowerRatio / Real.log r)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [add_zero] using hterm.const_add 1
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r < min (S.radius 0) 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min (S.pos 0) (by norm_num)))
  have hb : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      1 ≤ Real.log (S.radius (S.index r)) / Real.log r ∧
      Real.log (S.radius (S.index r)) / Real.log r ≤
        1 + Real.log S.lowerRatio / Real.log r := by
    filter_upwards [hpos, hsmall] with r hr hR
    have hr0 : r ≤ S.radius 0 := (hR.trans_le (min_le_left _ _)).le
    have hr1 : r < 1 := hR.trans_le (min_le_right _ _)
    obtain ⟨hlo, hhi⟩ := S.radius_index_bounds r hr hr0
    have hloglo := Real.log_le_log (mul_pos S.lower_pos hr) hlo
    rw [Real.log_mul S.lower_pos.ne' hr.ne'] at hloglo
    have hloghi := Real.log_le_log (S.pos (S.index r)) hhi.le
    have hlogr : Real.log r < 0 := Real.log_neg hr hr1
    have h0 := mul_inv_cancel₀ hlogr.ne
    have hl := mul_le_mul_of_nonpos_right hloglo (inv_nonpos.mpr hlogr.le)
    have hu := mul_le_mul_of_nonpos_right hloghi (inv_nonpos.mpr hlogr.le)
    simp only [div_eq_mul_inv]
    constructor <;> nlinarith [hl, hu, h0]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)


/-- Bounds for the last scale not yet below the actual radius. -/
theorem radius_previous_index_bounds (r : ℝ) (hr : 0 < r) (hr0 : r ≤ S.radius 0) :
    r ≤ S.radius (S.index r - 1) ∧ S.radius (S.index r - 1) ≤ r/S.lowerRatio := by
  have hn := S.index_pos r hr hr0
  refine ⟨S.le_radius_of_lt_index r hr _ (Nat.sub_lt hn (by omega)), ?_⟩
  have hs := S.step_lower (S.index r - 1)
  rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hn)] at hs
  have hi := S.radius_index_lt r hr
  apply (le_div_iff₀ S.lower_pos).mpr
  nlinarith

theorem divide_tendsto_zeroWithin {c : ℝ} (hc : 0 < c) :
    Tendsto (fun r : ℝ => r/c) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa using
      ((continuous_id.div_const c).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  · filter_upwards [(show ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin)] with r hr
    exact div_pos hr hc

theorem index_div_tendsto_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun r : ℝ => S.index (r/c)) (𝓝[>] (0 : ℝ)) atTop :=
  S.index_tendsto_atTop.comp (divide_tendsto_zeroWithin hc)

theorem previous_index_div_tendsto_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun r : ℝ => S.index (r/c)-1) (𝓝[>] (0 : ℝ)) atTop := by
  have hs : Tendsto (fun n : ℕ => n-1) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro N
    filter_upwards [eventually_ge_atTop (N+1)] with n hn
    omega
  exact hs.comp (S.index_div_tendsto_atTop hc)

theorem log_radius_index_div_ratio_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (fun r : ℝ => Real.log (S.radius (S.index (r/c)))/Real.log r)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  apply tendsto_log_ratio_of_scaled_bounds _ (div_pos S.lower_pos hc) (one_div_pos.mpr hc)
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r < c*S.radius 0 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (mul_pos hc (S.pos 0)))
  filter_upwards [hpos, hsmall] with r hr hR
  have hR' : r/c ≤ S.radius 0 := by apply (div_le_iff₀ hc).mpr; nlinarith
  obtain ⟨hl, hu⟩ := S.radius_index_bounds (r/c) (div_pos hr hc) hR'
  constructor
  · convert hl using 1 <;> ring
  · convert hu.le using 1 <;> ring

theorem log_radius_previous_index_div_ratio_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (fun r : ℝ => Real.log (S.radius (S.index (r/c)-1))/Real.log r)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  apply tendsto_log_ratio_of_scaled_bounds _ (one_div_pos.mpr hc)
    (one_div_pos.mpr (mul_pos hc S.lower_pos))
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r < c*S.radius 0 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (mul_pos hc (S.pos 0)))
  filter_upwards [hpos, hsmall] with r hr hR
  have hR' : r/c ≤ S.radius 0 := by apply (div_le_iff₀ hc).mpr; nlinarith
  obtain ⟨hl, hu⟩ := S.radius_previous_index_bounds (r/c) (div_pos hr hc) hR'
  constructor
  · convert hl using 1 <;> ring
  · convert hu using 1 <;> field_simp <;> ring

end GeometricScales
end HarmonicMeasure

