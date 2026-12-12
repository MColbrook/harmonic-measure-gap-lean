module

public import HarmonicMeasure.CouplingPartition

@[expose] public section


/-! Uniform coarse energy transport for actual source cells and actual
supported piece probabilities. Unlike the sharper small-mesh limit estimate,
this inequality uses no scale threshold and is suited to local capacity
witnesses. The pointwise distance bound is proved by the reviewed actual
coupling geometry; Tonelli then gives the full singular-kernel inequality. -/
noncomputable section
open Set Filter Function MeasureTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Approximation
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

theorem coupling_pair_integral_coarse_bound (μ : Measure X) [IsFiniteMeasure μ]
    (q : ℕ) (A B : Set X) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (z w : X) (mi mj L : ℝ) (hmi : 0 ≤ mi) (hmj : 0 ≤ mj) (hL : 2 ≤ L)
    (hsep : max mi mj ≤ dist z w)
    (hSourceA : ∀ x∈A,dist x z ≤ mi) (hSourceB : ∀ y∈B,dist y w ≤ mj)
    (ν₁ ν₂ : ProbabilityMeasure X)
    (hν₁ : (ν₁ : Measure X) (Metric.closedBall z (mi/(2*L)))ᶜ=0)
    (hν₂ : (ν₂ : Measure X) (Metric.closedBall w (mj/(2*L)))ᶜ=0) :
    μ A*μ B*(∫⁻ v,rieszKernel q v.1 v.2 ∂(ν₁ : Measure X).prod (ν₂ : Measure X)) ≤
      (6 : ENNReal)^q*(∫⁻ v,rieszKernel q v.1 v.2 ∂(μ.restrict A).prod (μ.restrict B)) := by
  let S := (μ.restrict A).prod (μ.restrict B)
  let T := (ν₁ : Measure X).prod (ν₂ : Measure X)
  let K : X×X → ENNReal := fun v => rieszKernel q v.1 v.2
  haveI : IsFiniteMeasure S := by dsimp only [S];infer_instance
  haveI : IsProbabilityMeasure T := by dsimp only [T];infer_instance
  have hK : Measurable K := (rieszKernel_continuous q).measurable
  have hAc : (μ.restrict A) Aᶜ=0 := by rw [Measure.restrict_apply hA.compl];simp
  have hBc : (μ.restrict B) Bᶜ=0 := by rw [Measure.restrict_apply hB.compl];simp
  have hSA : S (A×ˢB)ᶜ=0 := Measure.measure_prod_compl_eq_zero hAc hBc
  have hTA : T (Metric.closedBall z (mi/(2*L))×ˢMetric.closedBall w (mj/(2*L)))ᶜ=0 :=
    Measure.measure_prod_compl_eq_zero hν₁ hν₂
  have hJoint : ∀ᵐ v ∂S.prod T,v∈(A×ˢB)×ˢ
      (Metric.closedBall z (mi/(2*L))×ˢMetric.closedBall w (mj/(2*L))) :=
    ae_iff.mpr (Measure.measure_prod_compl_eq_zero hSA hTA)
  have hBound : ∀ᵐ v ∂S.prod T,K v.2 ≤ (6 : ENNReal)^q*K v.1 := by
    filter_upwards [hJoint] with v hv
    exact coupling_rieszKernel_bound q z w v.1.1 v.1.2 v.2.1 v.2.2 mi mj L hmi hmj hL hsep
      (hSourceA _ hv.1.1) (hSourceB _ hv.1.2) hv.2.1 hv.2.2
  have hSuniv : S univ=μ A*μ B := by
    dsimp only [S]
    rw [←univ_prod_univ,Measure.prod_prod]
    simp only [Measure.restrict_apply_univ]
  calc
    _ = ∫⁻ v,K v.2 ∂S.prod T := by rw [coupling_lintegral_snd S T K hK,hSuniv]
    _ ≤ ∫⁻ v,(6 : ENNReal)^q*K v.1 ∂S.prod T := lintegral_mono_ae hBound
    _ = ∫⁻ v,(6 : ENNReal)^q*K v ∂S :=
      coupling_lintegral_fst_probability S T _ (measurable_const.mul hK)
    _ = _ := lintegral_const_mul _ hK

end HarmonicMeasure.Approximation
