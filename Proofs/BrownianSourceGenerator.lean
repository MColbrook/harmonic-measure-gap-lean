module

public import BrownianGenerator
public import HeatDensityC0

@[expose] public section


/-! Actual Brownian generator of every regularized finite compact source.
Time continuity, tail derivatives, C0 Gaussian decay and actual heat
semigroup formulas discharge all hypotheses of the generic generator lemma.
No bounded full potential, Sobolev gradient or finite-energy assumption is
used. Atomic sources are included. -/

noncomputable section
open Set Filter MeasureTheory
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ContDiff ZeroAtInfty NNReal ENNReal

namespace HarmonicMeasure.Heat

theorem realHeat_density (d : ℕ) (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    {t τ : ℝ} (ht : 0 < t) (hτ : 0 < τ) (x : Ambient d) :
    realHeat d t (density d μ τ) x = density d μ (t + τ) x := by
  let F := densityC0 d μ K hK hμ τ hτ
  have hbound (y : Ambient d) : ‖F y‖ ≤ ‖F‖ := by
    rw [←ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    exact BoundedContinuousFunction.norm_coe_le_norm F.toBCF y
  have hi := realHeat_integrable d ht F.continuous.measurable
    hbound x
  change Integrable (fun y => kernel d t (x - y) * density d μ τ y) at hi
  have h0 (y : Ambient d) : 0 ≤ kernel d t (x - y) * density d μ τ y :=
    mul_nonneg (kernel_pos d ht _).le (integral_nonneg fun z => (kernel_pos d hτ _).le)
  have he : (∫⁻ y, ENNReal.ofReal (kernel d t (x - y) * density d μ τ y)) =
      ENNReal.ofReal (density d μ (t + τ) x) := by
    simpa only [heatOperator, ENNReal.ofReal_mul (kernel_pos d ht _).le] using
      heatOperator_density d μ ht hτ x
  rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0)] at he
  have hn : 0 ≤ density d μ (t + τ) x :=
    integral_nonneg (fun z => (kernel_pos d (add_pos ht hτ) _).le)
  simpa only [realHeat, ENNReal.toReal_ofReal (integral_nonneg h0),
    ENNReal.toReal_ofReal hn] using congrArg ENNReal.toReal he

def regularizedSourceGeneratorC0 (d : ℕ) (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    (τ : ℝ) (hτ : 0 < τ) : C₀(Ambient d, ℝ) :=
  (-(1 / 2 : ℝ)) • densityC0 d μ K hK hμ τ hτ

theorem brownianC0Semigroup_regularizedSource (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    {τ : ℝ} (hτ : 0 < τ) {s : ℝ≥0} (hs : 0 < s) (x : Ambient d) :
    brownianC0Semigroup d s (regularizedPotentialC0 d hd μ K hK hμ τ hτ) x =
      (regularizedPotential d μ (τ + (s : ℝ) / 2) x).toReal := by
  rw [brownianC0Semigroup_apply_pos d hs]
  exact (realHeat_regularizedPotential d hd μ K hK hμ
    (div_pos (NNReal.coe_pos.mpr hs) (by norm_num)) hτ x).2

theorem brownianC0Semigroup_regularizedSource_hasDerivAt (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    {τ : ℝ} (hτ : 0 < τ) {s : ℝ} (hs : 0 < s) (x : Ambient d) :
    HasDerivAt (fun r : ℝ => brownianC0Semigroup d (Real.toNNReal r)
      (regularizedPotentialC0 d hd μ K hK hμ τ hτ) x)
      (brownianC0Semigroup d (Real.toNNReal s)
        (regularizedSourceGeneratorC0 d μ K hK hμ τ hτ) x) s := by
  have hLinear : HasDerivAt (fun r : ℝ => τ + r / 2) (1 / 2) s := by
    convert! (hasDerivAt_const s τ).add ((hasDerivAt_id s).div_const 2) using 1
    norm_num
  have htau : 0 < τ + s / 2 := add_pos hτ (by positivity)
  have hD := (regularizedPotential_hasDerivAt_time d hd μ K hK hμ htau x).comp s hLinear
  have hG : brownianC0Semigroup d (Real.toNNReal s)
      (regularizedSourceGeneratorC0 d μ K hK hμ τ hτ) x =
      -(1 / 2 : ℝ) * density d μ (τ + s / 2) x := by
    rw [brownianC0Semigroup_apply_pos d (Real.toNNReal_pos.mpr hs),
      Real.coe_toNNReal s hs.le]
    change realHeat d (s / 2) (fun z => -(1 / 2 : ℝ) * density d μ τ z) x = _
    rw [realHeat_const_mul, realHeat_density d μ K hK hμ (by positivity) hτ, add_comm (s / 2) τ]
  have hval : -density d μ (τ + s / 2) x * (1 / 2) =
      brownianC0Semigroup d (Real.toNNReal s)
        (regularizedSourceGeneratorC0 d μ K hK hμ τ hτ) x := by rw [hG]; ring
  have hD' : HasDerivAt (fun r : ℝ => (regularizedPotential d μ (τ + r / 2) x).toReal)
      (brownianC0Semigroup d (Real.toNNReal s)
        (regularizedSourceGeneratorC0 d μ K hK hμ τ hτ) x) s := by
    simpa only [Function.comp_def] using hD.congr_deriv hval
  apply hD'.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hs] with r hr
  rw [brownianC0Semigroup_regularizedSource d hd μ K hK hμ hτ (Real.toNNReal_pos.mpr hr),
    Real.coe_toNNReal r hr.le]

theorem brownianC0Semigroup_integrated_evolution_of_pointwise_derivative
    (d : ℕ) (f g : C₀(Ambient d, ℝ))
    (h : ∀ (s : ℝ), 0 < s → ∀ x : Ambient d,
      HasDerivAt (fun r : ℝ => brownianC0Semigroup d (Real.toNNReal r) f x)
        (brownianC0Semigroup d (Real.toNNReal s) g x) s) (t : ℝ≥0) :
    brownianC0Semigroup d t f - f = (brownianC0Semigroup d).orbitIntegral g (t : ℝ) := by
  let S := brownianC0Semigroup d
  have hF (x : Ambient d) : Continuous (fun r : ℝ => S (Real.toNNReal r) f x) :=
    (MarkovProcess.c0EvalCLM x).continuous.comp (S.continuous_operator_toNNReal f)
  have hG (x : Ambient d) : Continuous (fun r : ℝ => S (Real.toNNReal r) g x) :=
    (MarkovProcess.c0EvalCLM x).continuous.comp (S.continuous_operator_toNNReal g)
  have hInt : IntervalIntegrable (fun r : ℝ => S (Real.toNNReal r) g) volume 0 (t : ℝ) :=
    (S.continuous_operator_toNNReal g).intervalIntegrable _ _
  ext x
  change S t f x - f x = S.orbitIntegral g (t : ℝ) x
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.coe_nonneg
    (hF x).continuousOn (fun r hr => h r hr.1 x) ((hG x).intervalIntegrable 0 (t : ℝ))
  calc
    _ = ∫ r in (0 : ℝ)..(t : ℝ), S (Real.toNNReal r) g x := by
      simpa only [Real.toNNReal_coe, Real.toNNReal_zero, S.zero_apply] using hFTC.symm
    _ = _ := (MarkovProcess.c0EvalCLM x).intervalIntegral_comp_comm hInt

theorem mem_generatorDomain_regularizedSource (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    {τ : ℝ} (hτ : 0 < τ) :
    regularizedPotentialC0 d hd μ K hK hμ τ hτ ∈ (brownianC0Semigroup d).generatorDomain :=
  HarmonicMeasure.Markov.mem_generatorDomain_of_integrated_evolution (brownianC0Semigroup d)
    _ _ (brownianC0Semigroup_integrated_evolution_of_pointwise_derivative d _ _
      (fun _ hs => brownianC0Semigroup_regularizedSource_hasDerivAt d hd μ K hK hμ hτ hs))

theorem generator_regularizedSource_eq (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    {τ : ℝ} (hτ : 0 < τ) :
    (brownianC0Semigroup d).generator
      ⟨regularizedPotentialC0 d hd μ K hK hμ τ hτ,
        mem_generatorDomain_regularizedSource d hd μ K hK hμ hτ⟩ =
      regularizedSourceGeneratorC0 d μ K hK hμ τ hτ :=
  HarmonicMeasure.Markov.generator_eq_of_integrated_evolution (brownianC0Semigroup d)
    _ _ (brownianC0Semigroup_integrated_evolution_of_pointwise_derivative d _ _
      (fun _ hs => brownianC0Semigroup_regularizedSource_hasDerivAt d hd μ K hK hμ hτ hs)) _


end HarmonicMeasure.Heat
