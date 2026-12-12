module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic

@[expose] public section


/-! Actual strictly increasing nonnegative exponents approaching alpha from
within (q,alpha). No sequence or limiting exponent is assumed as data. -/
noncomputable section
set_option autoImplicit false
open Filter
open scoped NNReal Topology
namespace HarmonicMeasure.Approximation

theorem exists_nnreal_exponents_approach_from_above
    (q α : ℝ) (hq : 0 ≤ q) (hα : q < α) :
    ∃ s : ℕ → NNReal, StrictMono s ∧
      (∀ j, q < (s j : ℝ) ∧ (s j : ℝ) < α) ∧
      Tendsto (fun j => (s j : ℝ)) atTop (𝓝 α) := by
  let gap : ℝ := α-q
  have hGap : 0 < gap := sub_pos.mpr hα
  let value : ℕ → ℝ := fun j => α-gap/((j : ℝ)+2)
  have hBounds (j : ℕ) : q < value j ∧ value j < α := by
    have hDen : 1 < (j : ℝ)+2 := by have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; linarith
    have hPos : 0 < (j : ℝ)+2 := zero_lt_one.trans hDen
    have hDiv : gap/((j : ℝ)+2) < gap := div_lt_self hGap hDen
    have hDivPos : 0 < gap/((j : ℝ)+2) := div_pos hGap hPos
    dsimp only [value,gap] at *
    constructor <;> linarith
  let s : ℕ → NNReal := fun j => ⟨value j,hq.trans (hBounds j).1.le⟩
  have hMono : StrictMono s := by
    intro i j hij
    have hDeni : 0 < (i : ℝ)+2 := by positivity
    have hIJ : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    have hDenij : (i : ℝ)+2 < (j : ℝ)+2 := by linarith
    have hDiv := div_lt_div_of_pos_left hGap hDeni hDenij
    change value i < value j
    dsimp only [value]
    linarith
  have hDenlim : Tendsto (fun j : ℕ => (j : ℝ)+2) atTop atTop := by
    have hShift : Tendsto (fun j : ℕ => j+2) atTop atTop := tendsto_add_atTop_nat 2
    have hCast := (tendsto_natCast_atTop_atTop :
      Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop).comp hShift
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_ofNat] using hCast
  have hDivlim : Tendsto (fun j : ℕ => gap/((j : ℝ)+2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hDenlim
  have hLimit : Tendsto value atTop (𝓝 α) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hDivlim
  exact ⟨s,hMono,hBounds,hLimit⟩

end HarmonicMeasure.Approximation
