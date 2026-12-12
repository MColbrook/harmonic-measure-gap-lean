module

public import HeatGradientFarField
public import Mathlib.Analysis.Normed.Module.RCLike.Real

@[expose] public section


/-! The literal exterior supremum and its power asymptotic. The supremum is
proved nonempty, and its values are bounded above at every sufficiently large
radius before any csSup inequality is used. -/
noncomputable section
open Filter Set Metric
open scoped Topology
namespace HarmonicMeasure.Heat
open HarmonicMeasure.Reduction

def exteriorScalarValues (d : ℕ) (f : Ambient d → ℝ) (R : ℝ) : Set ℝ :=
  f '' {x | R≤‖x‖}

def exteriorScalarSup (d : ℕ) (f : Ambient d → ℝ) (R : ℝ) : ℝ :=
  sSup (exteriorScalarValues d f R)

theorem exists_norm_threshold_of_eventually_cocompact (d : ℕ)
    {P : Ambient d → Prop} (h : ∀ᶠ x in cocompact (Ambient d),P x) :
    ∃ R : ℝ,∀ x : Ambient d,R≤‖x‖ → P x := by
  change {x | P x}∈cocompact (Ambient d) at h
  rw [←Metric.cobounded_eq_cocompact,←comap_norm_atTop] at h
  obtain ⟨s,hs,hsub⟩ := mem_comap.mp h
  obtain ⟨R,hR⟩ := Filter.eventually_atTop.mp hs
  exact ⟨R,fun x hx => hsub (hR ‖x‖ hx)⟩

theorem exteriorScalarValues_nonempty (d : ℕ) [NeZero d]
    (f : Ambient d → ℝ) (R : ℝ) : (exteriorScalarValues d f R).Nonempty := by
  obtain ⟨x,hx⟩ := exists_norm_eq (Ambient d) (le_max_right R 0)
  refine ⟨f x,x,?_,rfl⟩
  change R≤‖x‖
  rw [hx]
  exact le_max_left R 0

theorem exteriorScalarValues_bddAbove_of_power_bound
    (d q : ℕ) (f : Ambient d → ℝ) (hf : ∀ x,0≤f x)
    {R C : ℝ} (hR : 0<R)
    (hBound : ∀ x : Ambient d,R≤‖x‖ → ‖x‖^q*f x≤C) :
    BddAbove (exteriorScalarValues d f R) := by
  refine ⟨C/R^q,?_⟩
  rintro u ⟨x,hx,rfl⟩
  apply (le_div_iff₀ (pow_pos hR q)).mpr
  have hp : R^q≤‖x‖^q := pow_le_pow_left₀ hR.le hx q
  have h := (mul_le_mul_of_nonneg_right hp (hf x)).trans (hBound x hx)
  simpa only [mul_comm] using h

theorem exteriorScalarValues_eventually_bddAbove (d q : ℕ)
    (f : Ambient d → ℝ) (hf : ∀ x,0≤f x) (C : ℝ)
    (hlim : Tendsto (fun x : Ambient d => ‖x‖^q*f x)
      (cocompact (Ambient d)) (𝓝 C)) :
    ∀ᶠ R : ℝ in atTop,BddAbove (exteriorScalarValues d f R) := by
  have hsmall := Metric.tendsto_nhds.mp hlim 1 zero_lt_one
  simp only [Real.dist_eq] at hsmall
  obtain ⟨N,hN⟩ := exists_norm_threshold_of_eventually_cocompact d hsmall
  filter_upwards [eventually_ge_atTop (max N 1)] with R hR
  have hRN : N≤R := (le_max_left N 1).trans hR
  have hR0 : 0<R := lt_of_lt_of_le zero_lt_one ((le_max_right N 1).trans hR)
  apply exteriorScalarValues_bddAbove_of_power_bound d q f hf hR0 (C:=C+1)
  intro x hx
  have h := (abs_lt.mp (hN x (hRN.trans hx))).2
  linarith

theorem exteriorScalarSup_power_limit (d : ℕ) [NeZero d]
    (q : ℕ) (_hq : 0<q) (f : Ambient d → ℝ) (hf : ∀ x,0≤f x)
    (C : ℝ) (hlim : Tendsto (fun x : Ambient d => ‖x‖^q*f x)
      (cocompact (Ambient d)) (𝓝 C)) :
    Tendsto (fun R : ℝ => R^q*exteriorScalarSup d f R) atTop (𝓝 C) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/2
  have hδ : 0<δ := by dsimp [δ];positivity
  have hsmall := Metric.tendsto_nhds.mp hlim δ hδ
  simp only [Real.dist_eq] at hsmall
  obtain ⟨N,hN⟩ := exists_norm_threshold_of_eventually_cocompact d hsmall
  filter_upwards [eventually_ge_atTop (max N 1)] with R hR
  have hRN : N≤R := (le_max_left N 1).trans hR
  have hR1 : 1≤R := (le_max_right N 1).trans hR
  have hR0 : 0<R := lt_of_lt_of_le zero_lt_one hR1
  have hRp : 0<R^q := pow_pos hR0 q
  have hOut (x : Ambient d) (hx : R≤‖x‖) : |‖x‖^q*f x-C|<δ :=
    hN x (hRN.trans hx)
  have hBound (x : Ambient d) (hx : R≤‖x‖) : ‖x‖^q*f x≤C+δ := by
    have h := (abs_lt.mp (hOut x hx)).2
    linarith
  have hBdd := exteriorScalarValues_bddAbove_of_power_bound d q f hf hR0 hBound
  have hNonempty := exteriorScalarValues_nonempty d f R
  have hUpper : exteriorScalarSup d f R≤(C+δ)/R^q := by
    apply csSup_le hNonempty
    rintro u ⟨x,hx,rfl⟩
    apply (le_div_iff₀ hRp).mpr
    have hp : R^q≤‖x‖^q := pow_le_pow_left₀ hR0.le hx q
    have h := (mul_le_mul_of_nonneg_right hp (hf x)).trans (hBound x hx)
    simpa only [mul_comm] using h
  have hUpper' : R^q*exteriorScalarSup d f R≤C+δ := by
    have h := mul_le_mul_of_nonneg_left hUpper hRp.le
    convert h using 1
    field_simp
  obtain ⟨x,hx⟩ := exists_norm_eq (Ambient d) hR0.le
  have hVal : f x≤exteriorScalarSup d f R :=
    le_csSup hBdd ⟨x,by change R≤‖x‖;rw [hx],rfl⟩
  have hLower : C-δ≤R^q*exteriorScalarSup d f R := by
    have h := (abs_lt.mp (hOut x (by rw [hx]))).1
    rw [hx] at h
    have hh := mul_le_mul_of_nonneg_left hVal hRp.le
    linarith
  rw [Real.dist_eq]
  have habs : |R^q*exteriorScalarSup d f R-C|≤δ := abs_le.mpr ⟨by linarith,by linarith⟩
  exact habs.trans_lt (by dsimp [δ];linarith)

end HarmonicMeasure.Heat
