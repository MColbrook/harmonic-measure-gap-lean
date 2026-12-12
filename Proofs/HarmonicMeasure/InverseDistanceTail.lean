module

public import RieszBasic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.Layercake

@[expose] public section


/-! Actual distribution-function bounds for inverse-distance powers. Positive
thresholds and exponents are explicit. This is the quantitative layer-cake
input for energy estimates from the actual ball-growth probabilities. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Potential
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

 theorem inverse_dist_superlevel_subset_ball (q : ℕ) (hq : 0<q)
    (t : ℝ) (ht : 0<t) (x : X) :
    {y : X | t<(dist x y)⁻¹^q}⊆Metric.closedBall x (t^(-1/(q : ℝ))) := by
  intro y hy
  change t<(dist x y)⁻¹^q at hy
  have hd : 0<dist x y := by
    have hn := dist_nonneg (x := x) (y := y)
    by_contra h
    have hz : dist x y=0 := le_antisymm (le_of_not_gt h) hn
    simp only [hz,inv_zero,zero_pow hq.ne'] at hy
    linarith
  have hqr : (q : ℝ)≠0 := by exact_mod_cast hq.ne'
  have hb : 0<t^(-1/(q : ℝ)) := Real.rpow_pos_of_pos ht _
  have hbq : (t^(-1/(q : ℝ)))^q=t⁻¹ := by
    rw [←Real.rpow_natCast,←Real.rpow_mul ht.le]
    rw [div_mul_cancel₀ _ hqr]
    exact Real.rpow_neg_one t
  have hyp : t<(dist x y^q)⁻¹ := by simpa only [inv_pow] using hy
  have hp : dist x y^q<(t^(-1/(q : ℝ)))^q := by
    rw [hbq]
    exact (lt_inv_comm₀ ht (pow_pos hd q)).mp hyp
  rw [Metric.mem_closedBall,dist_comm]
  apply le_of_lt
  by_contra h
  exact not_lt_of_ge (pow_le_pow_left₀ hb.le (le_of_not_gt h) q) hp

 theorem measure_inverse_dist_superlevel_le (μ : Measure X) [IsFiniteMeasure μ]
    (q : ℕ) (hq : 0<q) (C : ℝ≥0∞) (s : ℝ)
    (hg : ∀ x r,0<r → μ (Metric.closedBall x r)≤C*(ENNReal.ofReal r)^s)
    (t : ℝ) (ht : 0<t) :
    (μ.prod μ) {z : X×X | t<(dist z.1 z.2)⁻¹^q}≤
      μ univ*C*(ENNReal.ofReal (t^(-1/(q : ℝ))))^s := by
  have hm : MeasurableSet {z : X×X | t<(dist z.1 z.2)⁻¹^q} :=
    measurableSet_lt measurable_const ((continuous_fst.dist continuous_snd).measurable.inv.pow_const q)
  rw [Measure.prod_apply hm]
  calc
    _ ≤ ∫⁻ _ : X,C*(ENNReal.ofReal (t^(-1/(q : ℝ))))^s ∂μ := by
      apply lintegral_mono
      intro x
      exact (measure_mono (inverse_dist_superlevel_subset_ball q hq t ht x)).trans
        (hg x _ (Real.rpow_pos_of_pos ht _))
    _ = _ := by simp only [lintegral_const];ac_rfl

end HarmonicMeasure.Potential
