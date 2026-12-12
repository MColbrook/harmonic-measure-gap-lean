module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Tactic

@[expose] public section


/-! A genuine common smooth localization near a compact core. Mathlib's
proved smooth-support theorem and smooth transition are reused. The one
neighborhood radius is derived by compactness, not postulated. -/
noncomputable section
open Filter Set Metric Function
open scoped Topology ContDiff
namespace HarmonicMeasure.Annular
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem compact_core_smooth_cutoff (A U : Set E) (hA : IsCompact A)
    (hU : IsOpen U) (hAU : A⊆U) (hUC : IsCompact (closure U)) :
    ∃ χ : E → ℝ,ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ x,0≤χ x ∧ χ x≤1) ∧
      HasCompactSupport χ ∧ tsupport χ⊆closure U ∧ ∃ r : ℝ,0<r ∧
        ∀ x∈A,∀ y,‖x-y‖<r → χ y=1 := by
  by_cases hAe : A=∅
  · subst A
    refine ⟨fun _ => 0,contDiff_const,(fun _ => ⟨le_rfl,by norm_num⟩),by simp [HasCompactSupport,tsupport],by simp [tsupport],
      1,by norm_num,?_⟩
    simp
  obtain ⟨g,hgSupp,hg,hgRange⟩ := hU.exists_contDiff_support_eq (n := ⊤)
  obtain ⟨a,ha,hMin⟩ := hA.exists_isMinOn (Set.nonempty_iff_ne_empty.mpr hAe) hg.continuous.continuousOn
  let m : ℝ := g a
  have hm : 0<m := by
    have hnon : 0≤g a := (hgRange ⟨a,rfl⟩).1
    have hne : g a≠0 := by
      change a∈Function.support g
      rw [hgSupp]
      exact hAU ha
    exact lt_of_le_of_ne hnon hne.symm
  let χ : E → ℝ := fun x => Real.smoothTransition ((2/m)*g x)
  have hχ : ContDiff ℝ (⊤ : ℕ∞) χ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul hg)
  have hχsupport : Function.support χ⊆U := by
    intro x hx
    rw [←hgSupp]
    change g x≠0
    intro hz
    exact hx (by simp only [χ,hz,mul_zero,Real.smoothTransition.zero])
  have hχtsupport : tsupport χ⊆closure U := closure_mono hχsupport
  have hχcompact : HasCompactSupport χ := hUC.of_isClosed_subset isClosed_closure hχtsupport
  let N : Set E := {x | m/2<g x}
  have hN : IsOpen N := isOpen_lt continuous_const hg.continuous
  have hAN : A⊆N := by
    intro x hx
    have hmin : m≤g x := hMin (show x∈A from hx)
    change m/2<g x
    linarith
  obtain ⟨r,hr,hrN⟩ := hA.exists_cthickening_subset_open hN hAN
  refine ⟨χ,hχ,(fun x => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩),
    hχcompact,hχtsupport,r,hr,?_⟩
  intro x hx y hxy
  have hy : y∈cthickening r A := mem_cthickening_of_dist_le y x r A hx (by
    simpa only [dist_eq_norm,norm_sub_rev] using hxy.le)
  have hgy : m/2<g y := hrN hy
  apply Real.smoothTransition.one_of_one_le
  change 1≤(2/m)*g y
  rw [show (2/m)*g y=2*g y/m by ring]
  exact (le_div_iff₀ hm).mpr (by linarith)

end HarmonicMeasure.Annular
