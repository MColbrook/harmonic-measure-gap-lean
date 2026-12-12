module

public import HeatSourceTime
public import HeatTailSmooth
public import HeatPotentialLimit
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section


/-! Actual real tail limits and the separated-source Gaussian error limit.
Finiteness is established before converting the extended heat tail to an
ordinary integral. Mathlib's improper-integral tail theorem and exponential
versus real-power asymptotic then apply to the literal functions. -/

noncomputable section
open Set Filter MeasureTheory
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ENNReal

namespace HarmonicMeasure.Heat

theorem regularizedPotential_toReal_eq_time_integral (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    {τ : ℝ} (hτ : 0 < τ) (x : Ambient d) :
    IntegrableOn (fun s : ℝ => density d μ s x) (Ioi τ) ∧
      (regularizedPotential d μ τ x).toReal = ∫ s in Ioi τ, density d μ s x := by
  have hm : Measurable (fun s : ℝ => density d μ s x) :=
    (density_joint_measurable d μ).comp (measurable_id.prodMk measurable_const)
  have hn : ∀ᵐ s ∂volume.restrict (Ioi τ), 0 ≤ density d μ s x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact integral_nonneg (fun y => (kernel_pos d (hτ.trans hs) _).le)
  have hi : IntegrableOn (fun s : ℝ => density d μ s x) (Ioi τ) :=
    ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr
      (lt_top_iff_ne_top.mpr (regularizedPotential_ne_top_of_compact_source d hd μ hτ K hK hμ x))⟩
  refine ⟨hi, ?_⟩
  have he := congrArg ENNReal.toReal (ofReal_integral_eq_lintegral_ofReal hi hn)
  simpa only [ENNReal.toReal_ofReal (integral_nonneg_of_ae hn), regularizedPotential] using he.symm

theorem regularizedPotential_toReal_tendsto_atTop (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0) (x : Ambient d) :
    Tendsto (fun τ : ℝ => (regularizedPotential d μ τ x).toReal) atTop (𝓝 0) := by
  have ht := tendsto_integral_Ioi_zero (f := fun s : ℝ => density d μ s x)
    (μ := (volume : Measure ℝ)) tendsto_id
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
  exact (regularizedPotential_toReal_eq_time_integral d hd μ K hK hμ hτ x).2.symm

theorem regularizedPotential_toReal_tendsto_zero_of_ne_top (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ] (x : Ambient d)
    (hU : newtonianPotential d μ x ≠ ⊤) :
    Tendsto (fun τ : ℝ => (regularizedPotential d μ τ x).toReal) (𝓝[>] (0 : ℝ))
      (𝓝 (newtonianPotential d μ x).toReal) :=
  (ENNReal.continuousAt_toReal hU).tendsto.comp (regularizedPotential_tendsto_zero d hd μ x)

theorem gaussian_separation_error_tendsto_zero (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    Tendsto (fun τ : ℝ => C * (4 * Real.pi * τ) ^ (-(d : ℝ) / 2) *
      Real.exp (-δ ^ 2 / (4 * τ))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hb : 0 < δ ^ 2 / 4 := by positivity
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    ((d : ℝ) / 2) (δ ^ 2 / 4) hb).comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have hc := hh.const_mul (C * (4 * Real.pi) ^ (-(d : ℝ) / 2))
  have hc' : Tendsto (fun τ : ℝ => (C * (4 * Real.pi) ^ (-(d : ℝ) / 2)) *
      ((τ⁻¹) ^ ((d : ℝ) / 2) * Real.exp (-(δ ^ 2 / 4) * τ⁻¹)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using hc
  apply hc'.congr'
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  rw [Real.mul_rpow (by positivity : 0 ≤ 4 * Real.pi) hτ.le]
  have he : -δ ^ 2 / (4 * τ) = -(δ ^ 2 / 4) * τ⁻¹ := by ring
  have hp : τ ^ (-(d : ℝ) / 2) = (τ⁻¹) ^ ((d : ℝ) / 2) := by
    rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg_eq_inv_rpow]
  rw [he, hp]
  ring


end HarmonicMeasure.Heat
