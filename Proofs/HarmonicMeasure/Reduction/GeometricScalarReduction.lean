module

public import HarmonicMeasure.Reduction.CurvatureTrim
public import HarmonicMeasure.Reduction.WeakTight
public import HarmonicMeasure.Relaxation.Minorants

@[expose] public section


/-!
Conditional geometric-to-scalar transport from Sections 4-6.  Every analytic
prerequisite is an explicit hypothesis on the original smooth functions and
Lebesgue integrals.  No hypothesis postulates the desired limit-law mean or
minorant constraints.  This file does not prove the heat-dimension, trimming
or expanding-ball/contact-geometric estimates, and is not the main theorem.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace HarmonicMeasure.Reduction

structure AnalyticPrerequisites (d : ℕ) (v : ℕ → Ambient d → ℝ)
    (ψ : Ambient d → ℝ) (ℓ : ℕ → ℝ) (u : ℝ) : Prop where
  smooth : ∀ n, ContDiff ℝ ∞ (v n)
  positive : ∀ n x, 0 < v n x
  cutoff_smooth : ContDiff ℝ ∞ ψ
  cutoff_compact : HasCompactSupport ψ
  cutoff_range : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1
  weight_mass_positive : ∀ n, 0 < totalWeight volume (fun x => ψ x * energyWeight (v n) x)
  trace_nonnegative : ∀ n x, 0 ≤ hessianTrace (v n) x
  trace_integrable : ∀ n, Integrable (hessianTrace (v n)) volume
  trace_mass : ∀ n, (∫ x, hessianTrace (v n) x) = 1
  scale_positive : ∀ n, 0 < ℓ n
  scale_diverges : Tendsto ℓ atTop atTop
  weight_asymptotic : Tendsto
    (fun n => totalWeight volume (fun x => ψ x * energyWeight (v n) x) / ℓ n)
    atTop (𝓝 (1 + u))
  normal_asymptotic : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    u - ε ≤ (∫ x, ψ x * normalSecond (rawHessian (v n) x) (gradient (v n) x)) / ℓ n
  trim : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∃ A : ℕ → Set (Ambient d),
    (∀ n, MeasurableSet (A n)) ∧
    (∀ n, ∀ x ∈ A n, ‖rawHessian (v n) x‖ / energyWeight (v n) x ≤ C) ∧
    ∀ᶠ n in atTop,
      (∫ x in (A n)ᶜ, ψ x * (energyWeight (v n) x + ‖rawHessian (v n) x‖)) / ℓ n ≤ η
  minorant_numerators : ∀ G B : ℝ → ℝ, Relaxation.IsMinorant (d - 1) G B →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (∫ x, (ψ x * energyWeight (v n) x) * B (curvature (v n) x)) / ℓ n ≤ ε

def curvatureLaws (d : ℕ) (v : ℕ → Ambient d → ℝ) (ψ : Ambient d → ℝ)
    (ℓ : ℕ → ℝ) (u : ℝ) (H : AnalyticPrerequisites d v ψ ℓ u) : ℕ → ProbabilityMeasure ℝ :=
  fun n => curvatureProbability d (v n) ψ (H.smooth n) (H.positive n)
    H.cutoff_smooth.continuous H.cutoff_compact (fun x => (H.cutoff_range x).1)
    (H.weight_mass_positive n)

theorem actual_minorant_numerator_integrable (d m : ℕ) (v ψ : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0 < v x)
    (hψ : Continuous ψ) (hsupp : HasCompactSupport ψ) (hψ0 : ∀ x, 0 ≤ ψ x)
    (hZ : 0 < totalWeight volume (fun x => ψ x * energyWeight v x))
    (G B : ℝ → ℝ) (hB : Relaxation.IsMinorant m G B) :
    Integrable B (weightedLaw volume (fun x => ψ x * energyWeight v x) (curvature v)) ∧
      Integrable (fun x => (ψ x * energyWeight v x) * B (curvature v x)) volume := by
  have hprob := weightedLaw_isProbability volume (fun x => ψ x * energyWeight v x) (curvature v)
    (fun x => mul_nonneg (hψ0 x) (pointWeight_nonnegative _ _ (hpos x)))
    (cutoff_weight_integrable d v ψ hv hpos hψ hsupp) hZ
    (smooth_curvature_measurable d v hv hpos)
  have hfirst := actual_curvature_law_firstMoment d v ψ hv hpos hψ hsupp hψ0 hZ
  have hBi := hB.integrable hprob hfirst
  refine ⟨hBi, ?_⟩
  exact (integrable_weightedLaw_iff volume (fun x => ψ x * energyWeight v x) (curvature v)
    (fun x => mul_nonneg (hψ0 x) (pointWeight_nonnegative _ _ (hpos x)))
    (hψ.mul (smooth_energyWeight_continuous d v hv hpos)).measurable hZ
    (smooth_curvature_measurable d v hv hpos) B hB.continuous.measurable).mp hBi

theorem exists_limit_law_of_analytic_prerequisites (d : ℕ)
    (v : ℕ → Ambient d → ℝ) (ψ : Ambient d → ℝ) (ℓ : ℕ → ℝ)
    (u : ℝ) (hu : 0 ≤ u) (H : AnalyticPrerequisites d v ψ ℓ u) :
    ∃ ν : ProbabilityMeasure ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => curvatureLaws d v ψ ℓ u H (φ n)) atTop (𝓝 ν) ∧
      Integrable (fun x : ℝ => x) (ν : Measure ℝ) ∧
      u / (1 + u) ≤ ∫ x, x ∂(ν : Measure ℝ) ∧
      ∀ G B : ℝ → ℝ, Relaxation.IsMinorant (d - 1) G B →
        (∀ n, Integrable (fun x => (ψ x * energyWeight (v n) x) * B (curvature (v n) x)) volume) ∧
        Integrable B (ν : Measure ℝ) ∧ (∫ x, B x ∂(ν : Measure ℝ)) ≤ 0 := by
  let νs := curvatureLaws d v ψ ℓ u H
  have his : ∀ n, Integrable (fun x : ℝ => x) (νs n : Measure ℝ) := by
    intro n
    exact actual_curvature_law_firstMoment d (v n) ψ (H.smooth n) (H.positive n)
      H.cutoff_smooth.continuous H.cutoff_compact (fun x => (H.cutoff_range x).1)
      (H.weight_mass_positive n)
  have hκ : 0 < 1 + u := by linarith
  have hUI : FirstMomentTailUI νs := actual_geometric_trim_implies_UI d v ψ
    H.smooth H.positive H.cutoff_smooth.continuous H.cutoff_compact
    (fun x => (H.cutoff_range x).1) H.weight_mass_positive
    ℓ H.scale_positive (1 + u) hκ H.weight_asymptotic H.trim
  obtain ⟨ν, φ, hφ, hweak, hfirst, hAll⟩ := exists_single_limit_all_linearGrowth νs his hUI
  have hφlim := hφ.tendsto_atTop
  have hMeanlim := (hAll (fun x : ℝ => x) continuous_id
    ⟨1, by norm_num, fun x => by linarith [abs_nonneg x]⟩).2
  have hMean : u / (1 + u) ≤ ∫ x, x ∂(ν : Measure ℝ) := by
    have h := mean_lower_of_raw_comparison
      (fun n => totalWeight volume (fun x => ψ x * energyWeight (v (φ n)) x))
      (fun n => ℓ (φ n))
      (fun n => ∫ x, ψ x * normalSecond (rawHessian (v (φ n)) x) (gradient (v (φ n)) x))
      (fun n => ∫ x, ψ x * hessianTrace (v (φ n)) x)
      (fun n => ∫ x, x ∂(νs (φ n) : Measure ℝ))
      (1 + u) (∫ x, x ∂(ν : Measure ℝ)) hκ
      (fun n => H.scale_positive (φ n)) (H.scale_diverges.comp hφlim)
      (H.weight_asymptotic.comp hφlim) hMeanlim
      (fun n => cutoff_trace_mass_range d (v (φ n)) ψ (H.smooth (φ n))
        H.cutoff_smooth.continuous H.cutoff_compact H.cutoff_range
        (H.trace_nonnegative (φ n)) (H.trace_integrable (φ n)) (H.trace_mass (φ n)))
      (fun n => actual_curvature_law_mean_comparison d (v (φ n)) ψ (H.smooth (φ n))
        (H.positive (φ n)) H.cutoff_smooth.continuous H.cutoff_compact
        (fun x => (H.cutoff_range x).1) (H.trace_nonnegative (φ n)) (H.weight_mass_positive (φ n)))
      (by
        intro ε hε
        have he := hφlim.eventually (H.normal_asymptotic ε hε)
        simpa only [add_sub_cancel_left] using he)
    simpa only [add_sub_cancel_left] using h
  refine ⟨ν, φ, hφ, hweak, hfirst, hMean, ?_⟩
  intro G B hB
  obtain ⟨C, hC, hdom, _⟩ := hB.uniform_bound
  obtain ⟨hBi, hBlim⟩ := hAll B hB.continuous ⟨C, hC, hdom⟩
  have hRaw : ∀ n, Integrable
      (fun x => (ψ x * energyWeight (v n) x) * B (curvature (v n) x)) volume := by
    intro n
    exact (actual_minorant_numerator_integrable d (d - 1) (v n) ψ (H.smooth n) (H.positive n)
      H.cutoff_smooth.continuous H.cutoff_compact (fun x => (H.cutoff_range x).1)
      (H.weight_mass_positive n) G B hB).2
  refine ⟨hRaw, hBi, ?_⟩
  apply minorant_upper_of_raw_numerator
    (fun n => totalWeight volume (fun x => ψ x * energyWeight (v (φ n)) x))
    (fun n => ℓ (φ n))
    (fun n => ∫ x, (ψ x * energyWeight (v (φ n)) x) * B (curvature (v (φ n)) x))
    (fun n => ∫ x, B x ∂(νs (φ n) : Measure ℝ))
    (1 + u) (∫ x, B x ∂(ν : Measure ℝ)) hκ
    (H.weight_asymptotic.comp hφlim) hBlim
    (fun n => (scaled_integral_weightedLaw volume
      (fun x => ψ x * energyWeight (v (φ n)) x) (curvature (v (φ n)))
      (fun x => mul_nonneg (H.cutoff_range x).1 (pointWeight_nonnegative _ _ (H.positive (φ n) x)))
      (H.cutoff_smooth.continuous.mul
        (smooth_energyWeight_continuous d (v (φ n)) (H.smooth (φ n)) (H.positive (φ n)))).measurable
      (H.weight_mass_positive (φ n))
      (smooth_curvature_measurable d (v (φ n)) (H.smooth (φ n)) (H.positive (φ n)))
      B hB.continuous.measurable).symm)
    (fun ε hε => hφlim.eventually (H.minorant_numerators G B hB ε hε))

theorem scalar_feasible_of_analytic_prerequisites (d : ℕ)
    (v : ℕ → Ambient d → ℝ) (ψ : Ambient d → ℝ) (ℓ : ℕ → ℝ)
    (u : ℝ) (hu : 0 ≤ u) (H : AnalyticPrerequisites d v ψ ℓ u) :
    u ∈ Relaxation.feasibleParameters (d - 1) := by
  obtain ⟨ν, φ, hφ, hweak, hfirst, hmean, hAll⟩ :=
    exists_limit_law_of_analytic_prerequisites d v ψ ℓ u hu H
  refine ⟨hu, (ν : Measure ℝ), inferInstance, hfirst, hmean, ?_⟩
  intro G B hB
  exact (hAll G B hB).2.2

theorem scalar_value_bound_of_analytic_prerequisites (d : ℕ) (hd : 3 ≤ d)
    (v : ℕ → Ambient d → ℝ) (ψ : Ambient d → ℝ) (ℓ : ℕ → ℝ)
    (u : ℝ) (hu : 0 ≤ u) (H : AnalyticPrerequisites d v ψ ℓ u) :
    u ≤ Relaxation.value (d - 1) := by
  exact le_csSup (Relaxation.feasible_bddAbove (by omega : 2 ≤ d - 1))
    (scalar_feasible_of_analytic_prerequisites d v ψ ℓ u hu H)

end HarmonicMeasure.Reduction

