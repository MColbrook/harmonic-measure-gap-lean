module

public import BrownianSourceGenerator
public import MarkovProcess.Trajectory.HarmonicRepresentation

@[expose] public section


/-! Genuine finite-horizon Dynkin identity for an actual regularized source,
and the explicit error bound on a domain separated from that source. All
generator and heat-density identifications are proved in the imported modules.
The geometric separation is a literal distance hypothesis to be discharged
by closed source neighbourhoods, not an assumed stopping/PDE conclusion. -/

noncomputable section
open Set Filter MeasureTheory
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ENNReal NNReal ZeroAtInfty

namespace HarmonicMeasure.Heat

theorem brownian_stopped_regularizedSource (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    {τ : ℝ} (hτ : 0 < τ) (U : Set (Ambient d)) (hU : IsOpen U)
    (T : ℝ≥0) (x : Ambient d) :
    (∫ omega, (regularizedPotential d μ τ
      (omega (MarkovProcess.ContinuousPath.exitTimeTrunc U T omega))).toReal
      ∂MarkovProcess.brownianMotionE x) +
      (∫ omega, (∫ s in (0 : ℝ)..(MarkovProcess.ContinuousPath.exitTimeTrunc U T omega : ℝ),
        (1 / 2 : ℝ) * density d μ τ (omega (Real.toNNReal s)))
        ∂MarkovProcess.brownianMotionE x) =
      (regularizedPotential d μ τ x).toReal := by
  let F : (brownianC0Semigroup d).generatorDomain :=
    ⟨regularizedPotentialC0 d hd μ K hK hμ τ hτ,
      mem_generatorDomain_regularizedSource d hd μ K hK hμ hτ⟩
  have hL (z : Ambient d) (_hz : z ∈ U) :
      (brownianC0Semigroup d).generator F z = -((1 / 2 : ℝ) * density d μ τ z) := by
    rw [generator_regularizedSource_eq d hd μ K hK hμ hτ]
    change -(1 / 2 : ℝ) * density d μ τ z = _
    ring
  exact (MarkovProcess.isFellerKernelSemigroupE (E := Ambient d)).integral_eval_exitTimeTrunc_add_eq_of_generator_eq_neg
    (hP := MarkovProcess.isConservative_heatSemigroupE)
    MarkovProcess.kolmogorovRegular_heatSemigroupE F U hU hL T x

theorem density_le_gaussian_of_separated (d : ℕ)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    {τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 ≤ δ) (z : Ambient d)
    (hsep : ∀ y ∈ K, δ ≤ ‖z - y‖) :
    density d μ τ z ≤ (μ univ).toReal * (4 * Real.pi * τ) ^ (-(d : ℝ) / 2) *
      Real.exp (-δ ^ 2 / (4 * τ)) := by
  have hpoint : ∀ᵐ y ∂μ, kernel d τ (z - y) ≤
      (4 * Real.pi * τ) ^ (-(d : ℝ) / 2) * Real.exp (-δ ^ 2 / (4 * τ)) := by
    filter_upwards [show ∀ᵐ y ∂μ, y ∈ K from ae_iff.mpr hμ] with y hy
    have hsq : δ ^ 2 ≤ ‖z - y‖ ^ 2 := by
      have hh := mul_nonneg (sub_nonneg.mpr (hsep y hy)) (add_nonneg (norm_nonneg (z - y)) hδ)
      nlinarith
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)))
      (Real.rpow_nonneg (by positivity) _)
  have hi := integral_mono_ae (density_integrand_integrable d μ K hK hμ τ z)
    (integrable_const ((4 * Real.pi * τ) ^ (-(d : ℝ) / 2) * Real.exp (-δ ^ 2 / (4 * τ)))) hpoint
  simpa only [density, integral_const, smul_eq_mul, Measure.real_def, mul_assoc] using hi

theorem integral_density_stopped_bound (d : ℕ)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    {τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 ≤ δ) (U : Set (Ambient d))
    (hsep : ∀ z ∈ U, ∀ y ∈ K, δ ≤ ‖z - y‖)
    (T : ℝ≥0) (omega : MarkovProcess.ContinuousPath (Ambient d)) :
    0 ≤ (∫ s in (0 : ℝ)..(MarkovProcess.ContinuousPath.exitTimeTrunc U T omega : ℝ),
      (1 / 2 : ℝ) * density d μ τ (omega (Real.toNNReal s))) ∧
    (∫ s in (0 : ℝ)..(MarkovProcess.ContinuousPath.exitTimeTrunc U T omega : ℝ),
      (1 / 2 : ℝ) * density d μ τ (omega (Real.toNNReal s))) ≤
      (T : ℝ) * ((1 / 2 : ℝ) * (μ univ).toReal * (4 * Real.pi * τ) ^ (-(d : ℝ) / 2) *
        Real.exp (-δ ^ 2 / (4 * τ))) := by
  let b := MarkovProcess.ContinuousPath.exitTimeTrunc U T omega
  let C := (1 / 2 : ℝ) * (μ univ).toReal * (4 * Real.pi * τ) ^ (-(d : ℝ) / 2) *
    Real.exp (-δ ^ 2 / (4 * τ))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hcont : Continuous (fun s : ℝ => (1 / 2 : ℝ) * density d μ τ (omega (Real.toNNReal s))) :=
    continuous_const.mul ((density_contDiff d μ K hK hμ τ).continuous.comp
      (omega.continuous.comp continuous_real_toNNReal))
  have hnonneg (s : ℝ) : 0 ≤ (1 / 2 : ℝ) * density d μ τ (omega (Real.toNNReal s)) := by
    exact mul_nonneg (by norm_num) (integral_nonneg (fun y => (kernel_pos d hτ _).le))
  refine ⟨intervalIntegral.integral_nonneg_of_forall b.coe_nonneg hnonneg, ?_⟩
  calc
    _ ≤ ∫ _s in (0 : ℝ)..(b : ℝ), C := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo b.coe_nonneg
        (hcont.intervalIntegrable _ _) intervalIntegrable_const
      intro s hs
      have hs' : Real.toNNReal s < b := by
        rw [←NNReal.coe_lt_coe, Real.coe_toNNReal s hs.1.le]
        exact hs.2
      have hin := MarkovProcess.ContinuousPath.mem_of_lt_exitTimeTrunc U T omega hs'
      have hb := density_le_gaussian_of_separated d μ K hK hμ hτ hδ
        (omega (Real.toNNReal s)) (hsep _ hin)
      simpa only [C, mul_assoc] using mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 1 / 2)
    _ = (b : ℝ) * C := by rw [intervalIntegral.integral_const]; simp [smul_eq_mul]
    _ ≤ (T : ℝ) * C := mul_le_mul_of_nonneg_right
      (NNReal.coe_le_coe.mpr (MarkovProcess.ContinuousPath.exitTimeTrunc_le U T omega)) hC

theorem expected_density_stopped_le (d : ℕ)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    {τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 ≤ δ) (U : Set (Ambient d))
    (hsep : ∀ z ∈ U, ∀ y ∈ K, δ ≤ ‖z - y‖) (T : ℝ≥0) (x : Ambient d) :
    (∫ omega, (∫ s in (0 : ℝ)..(MarkovProcess.ContinuousPath.exitTimeTrunc U T omega : ℝ),
      (1 / 2 : ℝ) * density d μ τ (omega (Real.toNNReal s)))
      ∂MarkovProcess.brownianMotionE x) ≤
      (T : ℝ) * ((1 / 2 : ℝ) * (μ univ).toReal * (4 * Real.pi * τ) ^ (-(d : ℝ) / 2) *
        Real.exp (-δ ^ 2 / (4 * τ))) := by
  have hbound := integral_density_stopped_bound d μ K hK hμ hτ hδ U hsep T
  simpa only [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul] using
    integral_mono_of_nonneg (μ := MarkovProcess.brownianMotionE x)
      (ae_of_all _ fun omega => (hbound omega).1)
      (integrable_const _) (ae_of_all _ fun omega => (hbound omega).2)


end HarmonicMeasure.Heat
