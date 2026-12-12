module

public import MarkovProcess.Semigroup.Generator

@[expose] public section


/-! Actual integrated evolution implies the actual semigroup generator limit.
Reuses Scott Armstrong's Apache-2.0 MarkovProcess generator and orbit-integral
theorems at commit 2486404169c10c774164626503aba4ed7c1f0da5, and Mathlib's
one-sided derivative quotient theorem. The concrete heat evolution identity
is a separate obligation, not a new assumed property of Brownian motion. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal

namespace HarmonicMeasure.Markov

theorem tendsto_nnreal_slope_of_hasDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} {F' : E} {u : ℝ} (hF : HasDerivAt F F' u) :
    Tendsto (fun h : ℝ≥0 => (h : ℝ)⁻¹ • (F (u + h) - F u)) (𝓝[>] 0) (𝓝 F') := by
  have hmap : Tendsto (fun h : ℝ≥0 => (h : ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact NNReal.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact NNReal.coe_pos.mpr hh
  exact hF.tendsto_slope_zero_right.comp hmap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable (S : MarkovProcess.Semigroup.StronglyContinuousContractionSemigroup E)

theorem tendsto_differenceQuotient_of_integrated_evolution (f g : E)
    (h : ∀ t : ℝ≥0, S t f - f = S.orbitIntegral g (t : ℝ)) :
    Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ • (S t f - f)) (𝓝[>] 0) (𝓝 g) := by
  have hd := S.hasDerivAt_orbitIntegral g 0
  simp only [Real.toNNReal_zero, S.zero_apply] at hd
  have hs := tendsto_nnreal_slope_of_hasDerivAt hd
  simpa only [zero_add, S.orbitIntegral_zero, sub_zero, ←h] using hs

theorem mem_generatorDomain_of_integrated_evolution (f g : E)
    (h : ∀ t : ℝ≥0, S t f - f = S.orbitIntegral g (t : ℝ)) :
    f ∈ S.generatorDomain :=
  S.mem_generatorDomain_of_tendsto (tendsto_differenceQuotient_of_integrated_evolution S f g h)

theorem generator_eq_of_integrated_evolution (f g : E)
    (h : ∀ t : ℝ≥0, S t f - f = S.orbitIntegral g (t : ℝ))
    (hf : f ∈ S.generatorDomain) : S.generator ⟨f, hf⟩ = g :=
  S.generator_eq_of_tendsto _ (tendsto_differenceQuotient_of_integrated_evolution S f g h)


end HarmonicMeasure.Markov
