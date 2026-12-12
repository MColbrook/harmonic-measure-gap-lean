module

public import RieszBasic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section


/-! Atomlessness is derived from an actual positive-exponent ball bound, so
conversion to a real inverse-distance representative never drops a charged
infinite diagonal. These are preparation lemmas for the energy estimate from
regular dyadic levels, rather than a finite-energy assumption. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Potential
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

omit [BorelSpace X] [SecondCountableTopology X] in
 theorem singleton_eq_zero_of_ball_growth (μ : Measure X) (C : ℝ≥0∞) (hC : C≠∞)
    (s : ℝ) (hs : 0<s)
    (hg : ∀ x r,0<r → μ (Metric.closedBall x r)≤C*(ENNReal.ofReal r)^s)
    (x : X) : μ {x}=0 := by
  let r : ℕ → ℝ := fun n => 1/((n : ℝ)+1)
  have hr (n : ℕ) : 0<r n := by dsimp [r];positivity
  have hlimr : Tendsto (fun n => ENNReal.ofReal (r n)) atTop (𝓝 0) :=
    by simpa only [ENNReal.ofReal_zero,Function.comp_def,r] using
      ENNReal.continuous_ofReal.tendsto 0 |>.comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hpow : Tendsto (fun n => (ENNReal.ofReal (r n))^s) atTop (𝓝 0) := by
    simpa only [ENNReal.zero_rpow_of_pos hs] using hlimr.ennrpow_const s
  have hlim : Tendsto (fun n => C*(ENNReal.ofReal (r n))^s) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hpow (Or.inr hC)
  apply le_antisymm _ bot_le
  apply ge_of_tendsto hlim
  exact Eventually.of_forall fun n => (measure_mono (show {x}⊆Metric.closedBall x (r n) from by
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact Metric.mem_closedBall_self (hr n).le)).trans (hg x (r n) (hr n))

 theorem ae_pairs_neq_of_ball_growth (μ : Measure X) [IsFiniteMeasure μ]
    (C : ℝ≥0∞) (hC : C≠∞) (s : ℝ) (hs : 0<s)
    (hg : ∀ x r,0<r → μ (Metric.closedBall x r)≤C*(ENNReal.ofReal r)^s) :
    ∀ᵐ z ∂μ.prod μ,z.1≠z.2 := by
  have hm : MeasurableSet {z : X×X | z.1≠z.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet.compl
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  filter_upwards [] with x
  apply ae_iff.mpr
  have hset : {a : X | x=a}={x} := by ext a;simp [eq_comm]
  simpa only [not_not,hset] using singleton_eq_zero_of_ball_growth μ C hC s hs hg x

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
 theorem rieszKernel_eq_ofReal_inverse_dist (q : ℕ) {x y : X} (hxy : x≠y) :
    rieszKernel q x y=ENNReal.ofReal ((dist x y)⁻¹^q) := by
  have hp : 0<dist x y := dist_pos.mpr hxy
  have hk : rieszKernel q x y≠∞ := by
    apply ENNReal.inv_ne_top.mpr
    exact pow_ne_zero q (edist_pos.mpr hxy).ne'
  rw [←ENNReal.ofReal_toReal hk]
  congr 1
  simp only [rieszKernel,ENNReal.toReal_inv,ENNReal.toReal_pow,edist_dist,
    ENNReal.toReal_ofReal (dist_nonneg : 0≤dist x y),inv_pow]

end HarmonicMeasure.Potential
