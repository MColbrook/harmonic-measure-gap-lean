module

public import HarmonicMeasure.Reduction.WeakLinearGrowth
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

@[expose] public section


/-!
Actual tightness and subsequence extraction.  Reuses Mathlib's Markov
inequality, Prokhorov compactness, Levy-Prokhorov topology and compact
sequential extraction.  The law is selected once, before all test functions.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace HarmonicMeasure.Reduction

theorem FirstMomentTailUI.bounded_firstMoment (νs : ℕ → ProbabilityMeasure ℝ)
    (his : ∀ n, Integrable (fun x : ℝ => x) (νs n : Measure ℝ))
    (hUI : FirstMomentTailUI νs) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∫ x, |x| ∂(νs n : Measure ℝ) ≤ C := by
  obtain ⟨C, hC, hbound⟩ := hUI.eventually_bounded_firstMoment νs his
  obtain ⟨N, hN⟩ := eventually_atTop.mp hbound
  let D : ℝ := C + ∑ n ∈ Finset.range N, |∫ x, |x| ∂(νs n : Measure ℝ)|
  have hsum : 0 ≤ ∑ n ∈ Finset.range N, |∫ x, |x| ∂(νs n : Measure ℝ)| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨D, by dsimp [D]; linarith, ?_⟩
  intro n
  by_cases hn : N ≤ n
  · have hb := hN n hn
    dsimp [D]
    linarith
  · have hb : |∫ x, |x| ∂(νs n : Measure ℝ)| ≤
        ∑ k ∈ Finset.range N, |∫ x, |x| ∂(νs k : Measure ℝ)| :=
      Finset.single_le_sum (fun k _ => abs_nonneg (∫ x, |x| ∂(νs k : Measure ℝ)))
        (Finset.mem_range.mpr (lt_of_not_ge hn))
    have ha := le_abs_self (∫ x, |x| ∂(νs n : Measure ℝ))
    dsimp [D]
    linarith

theorem mass_compl_Icc_le_of_firstMoment (ν : ProbabilityMeasure ℝ)
    (hi : Integrable (fun x : ℝ => x) (ν : Measure ℝ))
    (C : ℝ) (hbound : ∫ x, |x| ∂(ν : Measure ℝ) ≤ C)
    (R : ℝ) (hR : 0 < R) :
    (ν : Measure ℝ) (Icc (-R) R)ᶜ ≤ ENNReal.ofReal (C / R) := by
  have hia : Integrable (fun x : ℝ => |x|) (ν : Measure ℝ) := by
    simpa only [Real.norm_eq_abs] using hi.norm
  have hm := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all (ν : Measure ℝ) abs_nonneg) hia R
  have hsub : (Icc (-R) R)ᶜ ⊆ {x : ℝ | R ≤ |x|} := by
    intro x hx
    by_contra hn
    have hl : |x| ≤ R := (lt_of_not_ge hn).le
    exact hx (abs_le.mp hl)
  have hmono : ((ν : Measure ℝ) (Icc (-R) R)ᶜ).toReal ≤
      ((ν : Measure ℝ) {x : ℝ | R ≤ |x|}).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  have hprod : R * ((ν : Measure ℝ) (Icc (-R) R)ᶜ).toReal ≤ C := by
    have h := mul_le_mul_of_nonneg_left hmono hR.le
    change R * ((ν : Measure ℝ) {x : ℝ | R ≤ |x|}).toReal ≤ _ at hm
    linarith
  have hquot : ((ν : Measure ℝ) (Icc (-R) R)ᶜ).toReal ≤ C / R := by
    apply (le_div_iff₀ hR).mpr
    nlinarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top (ν : Measure ℝ) (Icc (-R) R)ᶜ)]
  exact ENNReal.ofReal_le_ofReal hquot

theorem tight_range_of_bounded_firstMoment (νs : ℕ → ProbabilityMeasure ℝ)
    (his : ∀ n, Integrable (fun x : ℝ => x) (νs n : Measure ℝ))
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ n, ∫ x, |x| ∂(νs n : Measure ℝ) ≤ C) :
    IsTightMeasureSet (range (fun n => (νs n : Measure ℝ))) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases htop : ε = ∞
  · refine ⟨∅, isCompact_empty, ?_⟩
    intro μ hμ
    simp [htop]
  · have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
    let R : ℝ := (C + 1) / ε.toReal
    have hR : 0 < R := div_pos (by linarith) hεr
    have hcal : C / R ≤ ε.toReal := by
      apply (div_le_iff₀ hR).mpr
      have heq : ε.toReal * R = C + 1 := by
        dsimp [R]
        field_simp [hεr.ne']
      linarith
    refine ⟨Icc (-R) R, isCompact_Icc, ?_⟩
    rintro μ ⟨n, rfl⟩
    apply (mass_compl_Icc_le_of_firstMoment (νs n) (his n) C (hbound n) R hR).trans
    calc
      ENNReal.ofReal (C / R) ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal hcal
      _ = ε := ENNReal.ofReal_toReal htop

theorem FirstMomentTailUI.exists_narrow_subsequence (νs : ℕ → ProbabilityMeasure ℝ)
    (his : ∀ n, Integrable (fun x : ℝ => x) (νs n : Measure ℝ))
    (hUI : FirstMomentTailUI νs) :
    ∃ ν : ProbabilityMeasure ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => νs (φ n)) atTop (𝓝 ν) := by
  obtain ⟨C, hC, hb⟩ := hUI.bounded_firstMoment νs his
  have hT := tight_range_of_bounded_firstMoment νs his C hC hb
  have heq : {((μ : ProbabilityMeasure ℝ) : Measure ℝ) | μ ∈ range νs} =
      range (fun n => (νs n : Measure ℝ)) := by
    ext μ
    constructor
    · rintro ⟨ν, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨νs n, ⟨n, rfl⟩, rfl⟩
  have hc : IsCompact (closure (range νs)) :=
    isCompact_closure_of_isTightMeasureSet (heq ▸ hT)
  obtain ⟨ν, hν, φ, hφ, hlim⟩ := hc.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  exact ⟨ν, φ, hφ, hlim⟩

theorem FirstMomentTailUI.comp_strictMono (νs : ℕ → ProbabilityMeasure ℝ)
    (hUI : FirstMomentTailUI νs) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    FirstMomentTailUI (fun n => νs (φ n)) := by
  intro ε hε
  obtain ⟨R, hR, htail⟩ := hUI ε hε
  exact ⟨R, hR, hφ.tendsto_atTop.eventually htail⟩

theorem exists_single_limit_all_linearGrowth (νs : ℕ → ProbabilityMeasure ℝ)
    (his : ∀ n, Integrable (fun x : ℝ => x) (νs n : Measure ℝ))
    (hUI : FirstMomentTailUI νs) :
    ∃ ν : ProbabilityMeasure ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => νs (φ n)) atTop (𝓝 ν) ∧
      Integrable (fun x : ℝ => x) (ν : Measure ℝ) ∧
      ∀ B : ℝ → ℝ, Continuous B →
        (∃ C : ℝ, 0 ≤ C ∧ ∀ x, |B x| ≤ C * (1 + |x|)) →
        Integrable B (ν : Measure ℝ) ∧
        Tendsto (fun n => ∫ x, B x ∂(νs (φ n) : Measure ℝ)) atTop
          (𝓝 (∫ x, B x ∂(ν : Measure ℝ))) := by
  obtain ⟨ν, φ, hφ, hlim⟩ := hUI.exists_narrow_subsequence νs his
  have hUIφ := hUI.comp_strictMono νs φ hφ
  obtain ⟨hi, hAll⟩ := weak_UI_transports_all_linearGrowth
    (fun n => νs (φ n)) ν hlim (fun n => his (φ n)) hUIφ
  exact ⟨ν, φ, hφ, hlim, hi, hAll⟩

end HarmonicMeasure.Reduction

