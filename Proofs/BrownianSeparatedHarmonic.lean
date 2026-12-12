module

public import BrownianSourceStopping
public import HeatSourceTailLimits

@[expose] public section


/-! Actual stopped harmonicity of a bounded Newtonian potential on domains
at positive distance from its actual compact source. Regularized source
Dynkin, the explicit Gaussian error and dominated convergence prove the
identity; no harmonic representation is assumed for the limiting potential.
-/

noncomputable section
open Set Filter MeasureTheory
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ENNReal NNReal

namespace HarmonicMeasure.Heat

theorem integral_regularizedPotential_stopped_tendsto (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (hU : ∀ z, newtonianPotential d μ z ≤ 1)
    (U : Set (Ambient d)) (hOpen : IsOpen U) (T : ℝ≥0) (x : Ambient d) :
    Tendsto (fun n : ℕ => ∫ omega, (regularizedPotential d μ (1 / ((n : ℝ) + 1))
      (omega (MarkovProcess.ContinuousPath.exitTimeTrunc U T omega))).toReal
      ∂MarkovProcess.brownianMotionE x) atTop
      (𝓝 (∫ omega, (newtonianPotential d μ
        (omega (MarkovProcess.ContinuousPath.exitTimeTrunc U T omega))).toReal
        ∂MarkovProcess.brownianMotionE x)) := by
  have hEval := MarkovProcess.ContinuousPath.measurable_eval_stoppingTime_borel
    (MarkovProcess.ContinuousPath.exitTimeTrunc U T)
    (MarkovProcess.ContinuousPath.isStoppingTime_exitTimeTrunc U hOpen T)
  apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
  · intro n
    exact ((regularizedPotential_measurable d μ (1 / ((n : ℝ) + 1))).ennreal_toReal.comp hEval).aestronglyMeasurable
  · exact integrable_const 1
  · intro n
    exact ae_of_all _ fun omega => by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      have h := ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤)
        (regularizedPotential_le_one d hd μ hU (by positivity : 0 < 1 / ((n : ℝ) + 1))
          (omega (MarkovProcess.ContinuousPath.exitTimeTrunc U T omega)))
      simpa only [ENNReal.toReal_one] using h
  · exact ae_of_all _ fun omega =>
      (ENNReal.continuousAt_toReal (ne_top_of_le_ne_top (by simp)
        (hU (omega (MarkovProcess.ContinuousPath.exitTimeTrunc U T omega))))).tendsto.comp
        (regularizedPotential_tendsto d hd μ _)

theorem expected_density_stopped_tendsto_zero (d : ℕ)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    {δ : ℝ} (hδ : 0 < δ) (U : Set (Ambient d))
    (hsep : ∀ z ∈ U, ∀ y ∈ K, δ ≤ ‖z - y‖) (T : ℝ≥0) (x : Ambient d) :
    Tendsto (fun n : ℕ => ∫ omega,
      (∫ s in (0 : ℝ)..(MarkovProcess.ContinuousPath.exitTimeTrunc U T omega : ℝ),
        (1 / 2 : ℝ) * density d μ (1 / ((n : ℝ) + 1)) (omega (Real.toNNReal s)))
      ∂MarkovProcess.brownianMotionE x) atTop (𝓝 0) := by
  let τ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hτpos (n : ℕ) : 0 < τ n := by dsimp [τ]; positivity
  have htau : Tendsto τ atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall hτpos⟩
  have hh := (gaussian_separation_error_tendsto_zero d hδ
    ((T : ℝ) * ((1 / 2 : ℝ) * (μ univ).toReal))).comp htau
  have hlimit : Tendsto (fun n : ℕ => (T : ℝ) *
      ((1 / 2 : ℝ) * (μ univ).toReal * (4 * Real.pi * τ n) ^ (-(d : ℝ) / 2) *
        Real.exp (-δ ^ 2 / (4 * τ n)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_assoc] using hh
  apply squeeze_zero _ _ hlimit
  · intro n
    exact integral_nonneg (fun omega =>
      (integral_density_stopped_bound d μ K hK hμ (hτpos n) hδ.le U hsep T omega).1)
  · intro n
    exact expected_density_stopped_le d μ K hK hμ (hτpos n) hδ.le U hsep T x

theorem brownian_stopped_newtonian_of_separated (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    (hU : ∀ z, newtonianPotential d μ z ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (U : Set (Ambient d)) (hOpen : IsOpen U)
    (hsep : ∀ z ∈ U, ∀ y ∈ K, δ ≤ ‖z - y‖) (T : ℝ≥0) (x : Ambient d) :
    (∫ omega, (newtonianPotential d μ
      (omega (MarkovProcess.ContinuousPath.exitTimeTrunc U T omega))).toReal
      ∂MarkovProcess.brownianMotionE x) = (newtonianPotential d μ x).toReal := by
  have hStop := integral_regularizedPotential_stopped_tendsto d hd μ hU U hOpen T x
  have hError := expected_density_stopped_tendsto_zero d μ K hK hμ hδ U hsep T x
  have hTotal := hStop.add hError
  have hIdentity : (fun n : ℕ =>
      (∫ omega, (regularizedPotential d μ (1 / ((n : ℝ) + 1))
        (omega (MarkovProcess.ContinuousPath.exitTimeTrunc U T omega))).toReal
        ∂MarkovProcess.brownianMotionE x) +
      (∫ omega, (∫ s in (0 : ℝ)..(MarkovProcess.ContinuousPath.exitTimeTrunc U T omega : ℝ),
        (1 / 2 : ℝ) * density d μ (1 / ((n : ℝ) + 1)) (omega (Real.toNNReal s)))
        ∂MarkovProcess.brownianMotionE x)) =
      (fun n : ℕ => (regularizedPotential d μ (1 / ((n : ℝ) + 1)) x).toReal) := by
    funext n
    exact brownian_stopped_regularizedSource d hd μ K hK hμ (by positivity) U hOpen T x
  rw [hIdentity, add_zero] at hTotal
  have hStart := (ENNReal.continuousAt_toReal (ne_top_of_le_ne_top (by simp) (hU x))).tendsto.comp
    (regularizedPotential_tendsto d hd μ x)
  exact tendsto_nhds_unique hTotal hStart


end HarmonicMeasure.Heat
