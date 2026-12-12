module

public import BrownianTargetRestart

@[expose] public section


/-! Actual landing-law domination for nested domains and a target in the
complement of the larger domain. Reuses the proved target-aware restart
identity, which permits infinite stopping times. -/

set_option autoImplicit false
noncomputable section
open scoped ENNReal
namespace HarmonicMeasure.Heat
open HarmonicMeasure.Reduction MeasureTheory Set

theorem brownianExitLaw_target_mono_of_subset (d : ℕ)
    (U V : Set (Ambient d)) (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    (A : Set (Ambient d)) (hA : MeasurableSet A) (hAU : A ⊆ Uᶜ) (x : Ambient d) :
    brownianExitLaw d V hV x A ≤ brownianExitLaw d U hU x A := by
  have hAV : A ⊆ Vᶜ := fun z hz hzV => hAU hz (hVU hzV)
  rw [brownianExitLaw_eq_restart_of_target_inside d U V hU hV hVU A hA hAV x]
  have hlow (z : Ambient d) : A.indicator (fun _ => (1 : ℝ≥0∞)) z ≤
      brownianExitLaw d U hU z A := by
    by_cases hzA : z ∈ A
    · rw [indicator_of_mem hzA,
        brownianExitLaw_apply_of_not_mem d U hU z (hAU hzA) A hA]
      simp only [hzA, ite_true]
      exact le_rfl
    · rw [indicator_of_notMem hzA]
      exact bot_le
  calc
    brownianExitLaw d V hV x A = ∫⁻ z, A.indicator (fun _ => (1 : ℝ≥0∞)) z
        ∂brownianExitLaw d V hV x := by rw [lintegral_indicator_const hA]; simp
    _ ≤ _ := lintegral_mono hlow

end HarmonicMeasure.Heat
