module

public import HarmonicMeasure.BallGrowthBasic
public import HarmonicMeasure.InverseDistanceTail
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section


/-! Quantitative actual Riesz energy from a positive-exponent ball bound.
The literal infinite diagonal is removed only after its product mass is proved
zero. Mathlib's layer-cake theorem (Kalle Kytola, Apache-2.0) and actual power
integral on a positive half-line provide the bound, without a finite-energy
premise. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Potential
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

 theorem rieszEnergy_le_of_ball_growth (μ : Measure X) [IsFiniteMeasure μ]
    (q : ℕ) (hq : 0<q) (C : ℝ≥0∞) (hC : C≠∞) (s : ℝ) (hs : (q : ℝ)<s)
    (hg : ∀ x r,0<r → μ (Metric.closedBall x r)≤C*(ENNReal.ofReal r)^s)
    (A : ℝ) (hA : 0<A) :
    rieszEnergy q μ≤(μ univ)^2*ENNReal.ofReal A+
      μ univ*C*ENNReal.ofReal (-A^(-s/(q : ℝ)+1)/(-s/(q : ℝ)+1)) := by
  have hqr : (0 : ℝ)<q := by exact_mod_cast hq
  have hs0 : 0<s := hqr.trans hs
  let f : X×X → ℝ := fun z => (dist z.1 z.2)⁻¹^q
  let F : ℝ → ℝ≥0∞ := fun t => (μ.prod μ) {z : X×X | t<f z}
  have hf : Measurable f := (continuous_fst.dist continuous_snd).measurable.inv.pow_const q
  have hfn (z : X×X) : 0≤f z := pow_nonneg (inv_nonneg.mpr dist_nonneg) q
  have he : rieszEnergy q μ=∫⁻ z,ENNReal.ofReal (f z) ∂μ.prod μ := by
    apply lintegral_congr_ae
    filter_upwards [ae_pairs_neq_of_ball_growth μ C hC s hs0 hg] with z hz
    exact rieszKernel_eq_ofReal_inverse_dist q hz
  have hlayer : rieszEnergy q μ=∫⁻ t in Ioi (0 : ℝ),F t := by
    rw [he]
    exact lintegral_eq_lintegral_meas_lt (μ.prod μ) (ae_of_all _ hfn) hf.aemeasurable
  have hsmall : (∫⁻ t in Ioc (0 : ℝ) A,F t)≤(μ univ)^2*ENNReal.ofReal A := by
    calc
      _ ≤ ∫⁻ _ in Ioc (0 : ℝ) A,(μ univ)^2 := by
        apply lintegral_mono
        intro t
        exact (measure_mono (Set.subset_univ _)).trans_eq (by
          change (μ.prod μ) univ=(μ univ)^2
          rw [Measure.prod_apply MeasurableSet.univ]
          simp only [Set.preimage_univ,lintegral_const,pow_two])
      _ = _ := by simp only [lintegral_const,Measure.restrict_apply MeasurableSet.univ,
        univ_inter,Real.volume_Ioc,sub_zero]
  have hp : -s/(q : ℝ) < -1 := by
    apply (div_lt_iff₀ hqr).mpr
    linarith
  have hint : IntegrableOn (fun t : ℝ => t^(-s/(q : ℝ))) (Ioi A) :=
    integrableOn_Ioi_rpow_of_lt hp hA
  have hpower (t : ℝ) (ht : 0<t) :
      (ENNReal.ofReal (t^(-1/(q : ℝ))))^s=ENNReal.ofReal (t^(-s/(q : ℝ))) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg ht.le _) hs0.le,
      ←Real.rpow_mul ht.le]
    congr 1
    ring
  have hlarge : (∫⁻ t in Ioi A,F t)≤
      μ univ*C*ENNReal.ofReal (-A^(-s/(q : ℝ)+1)/(-s/(q : ℝ)+1)) := by
    calc
      _ ≤ ∫⁻ t in Ioi A,(μ univ*C)*ENNReal.ofReal (t^(-s/(q : ℝ))) := by
        apply setLIntegral_mono' measurableSet_Ioi
        intro t ht
        have ht0 := hA.trans ht
        have hb := measure_inverse_dist_superlevel_le μ q hq C s hg t ht0
        rw [hpower t ht0] at hb
        exact hb
      _ = (μ univ*C)*(∫⁻ t in Ioi A,ENNReal.ofReal (t^(-s/(q : ℝ)))) := by
        rw [lintegral_const_mul]
        fun_prop
      _ = _ := by
        rw [←ofReal_integral_eq_lintegral_ofReal hint
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
              exact Real.rpow_nonneg (hA.trans ht).le _),integral_Ioi_rpow_of_lt hp hA]
  have hdis : Disjoint (Ioc (0 : ℝ) A) (Ioi A) :=
    Set.disjoint_left.mpr fun t ht1 ht2 => not_lt_of_ge ht1.2 ht2
  rw [hlayer,←Ioc_union_Ioi_eq_Ioi hA.le,lintegral_union measurableSet_Ioi hdis]
  exact add_le_add hsmall hlarge

end HarmonicMeasure.Potential
