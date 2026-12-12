module

public import HeatTestMass

@[expose] public section


/-! Exact source-mass bookkeeping for the cutoff in Lemma3.1. The error
is the actual measure of closure(U) minus F, without an unproved support
or measure decomposition assertion. -/
noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.Reduction
open scoped Topology ENNReal
namespace HarmonicMeasure.Heat

theorem cutoff_source_mass_le (d : ℕ) (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (F U : Set (Ambient d)) (hF : MeasurableSet F)
    (ψ : Ambient d → ℝ) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hψle : ∀ x,ψ x≤1) (hψU : tsupport ψ⊆U) :
    (∫ x,ψ x ∂μ)≤(μ F).toReal+(μ (closure U \ F)).toReal := by
  let E := closure U \ F
  have hE : MeasurableSet E := isClosed_closure.measurableSet.diff hF
  have hiF : Integrable (F.indicator (fun _ => (1 : ℝ))) μ := (integrable_const _).indicator hF
  have hiE : Integrable (E.indicator (fun _ => (1 : ℝ))) μ := (integrable_const _).indicator hE
  have hm : (∫ x,F.indicator (fun _ => (1 : ℝ)) x+E.indicator (fun _ => (1 : ℝ)) x ∂μ)=
      (μ F).toReal+(μ E).toReal := by
    rw [integral_add hiF hiE,integral_indicator_const _ hF,integral_indicator_const _ hE]
    simp only [smul_eq_mul,mul_one,measureReal_def]
  change (∫ x,ψ x ∂μ)≤(μ F).toReal+(μ E).toReal
  rw [←hm]
  apply integral_mono (hψ.integrable_of_hasCompactSupport hcψ) (hiF.add hiE)
  intro x
  change ψ x≤F.indicator (fun _ => (1 : ℝ)) x+E.indicator (fun _ => (1 : ℝ)) x
  by_cases hxF : x∈F
  · have hxE : x∉E := fun h => h.2 hxF
    simpa only [Set.indicator_of_mem hxF,Set.indicator_of_notMem hxE,add_zero] using hψle x
  · by_cases hxU : x∈closure U
    · have hxE : x∈E := ⟨hxU,hxF⟩
      simpa only [Set.indicator_of_notMem hxF,Set.indicator_of_mem hxE,zero_add] using hψle x
    · have hxE : x∉E := fun h => hxU h.1
      have hzero : ψ x=0 := by
        by_contra hn
        exact hxU (subset_closure (hψU (subset_tsupport ψ (Function.mem_support.mpr hn))))
      simp only [hzero,Set.indicator_of_notMem hxF,Set.indicator_of_notMem hxE,add_zero,le_refl]

end HarmonicMeasure.Heat
