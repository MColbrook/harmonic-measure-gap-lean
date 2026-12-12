module

public import HarmonicMeasure.CouplingPointBound
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

@[expose] public section


/-! Actual per-pair source/target coupling energy estimate by Tonelli.
Source points are integrated against genuine restricted cell measures and
target points against genuine supported probabilities. The singular diagonal
is retained as ENNReal infinity; no finite-energy or desired coupling-bound
premise is needed for this per-pair inequality. -/
noncomputable section
open Filter Set Function MeasureTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation

section ProductIntegrals
variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
 theorem coupling_lintegral_snd (μ : Measure Y) (ν : Measure Z) [SFinite ν]
    (f : Z → ENNReal) (hf : Measurable f) :
    (∫⁻ p,f p.2 ∂μ.prod ν)=μ univ*(∫⁻ z,f z ∂ν) := by
  calc
    _=(∫⁻ y,∫⁻ z,f z ∂ν ∂μ) := lintegral_prod _ (hf.comp measurable_snd).aemeasurable
    _=(∫⁻ z,f z ∂ν)*μ univ := lintegral_const _
    _=μ univ*(∫⁻ z,f z ∂ν) := mul_comm _ _

 theorem coupling_lintegral_fst_probability (μ : Measure Y) (ν : Measure Z) [IsProbabilityMeasure ν]
    (f : Y → ENNReal) (hf : Measurable f) :
    (∫⁻ p,f p.1 ∂μ.prod ν)=∫⁻ y,f y ∂μ := by
  calc
    _=(∫⁻ y,∫⁻ z,f y ∂ν ∂μ) := lintegral_prod _ (hf.comp measurable_fst).aemeasurable
    _=(∫⁻ y,f y ∂μ) := by simp only [lintegral_const,measure_univ,mul_one]
end ProductIntegrals

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

def nearRieszKernel (q : ℕ) (a : ℝ) (p : X×X) : ENNReal :=
  if dist p.1 p.2≤a then rieszKernel q p.1 p.2 else 0

 theorem measurable_nearRieszKernel (q : ℕ) (a : ℝ) :
    Measurable (nearRieszKernel (X := X) q a) := by
  change Measurable ({p : X×X | dist p.1 p.2≤a}.indicator (fun p => rieszKernel q p.1 p.2))
  exact (rieszKernel_continuous q).measurable.indicator
    (isClosed_le continuous_dist continuous_const).measurableSet

 theorem exists_coupling_pair_integral_bound (μ : Measure X) [IsFiniteMeasure μ]
    (q : ℕ) (a R ε : ℝ) (ha : 0<a) (hε : 0<ε) :
    ∃ δ : ℝ,0<δ ∧ ∀ A B : Set X,MeasurableSet A → MeasurableSet B →
      ∀ z w : X,∀ mi mj k L : ℝ,0≤mi → 0≤mj → mi≤k → mj≤k → 2≤L →
      max mi mj≤dist z w → (∀ x∈A,dist x z≤mi) → (∀ y∈B,dist y w≤mj) →
      (∀ x∈A,∀ y∈B,dist x y≤R) → 4*k<δ →
      ∀ ν₁ ν₂ : ProbabilityMeasure X,
        (ν₁ : Measure X) (Metric.closedBall z (mi/(2*L)))ᶜ=0 →
        (ν₂ : Measure X) (Metric.closedBall w (mj/(2*L)))ᶜ=0 →
        μ A*μ B*(∫⁻ p,rieszKernel q p.1 p.2 ∂(ν₁ : Measure X).prod (ν₂ : Measure X))≤
          (6 : ENNReal)^q*(∫⁻ p,nearRieszKernel q a p ∂(μ.restrict A).prod (μ.restrict B))+
          (∫⁻ p,rieszKernel q p.1 p.2 ∂(μ.restrict A).prod (μ.restrict B))+
          ENNReal.ofReal ε*μ A*μ B := by
  obtain ⟨δ,hδ,hpoint⟩ := exists_uniform_coupling_point_bound (X := X) q a R ε ha hε
  refine ⟨δ,hδ,?_⟩
  intro A B hA hB z w mi mj k L hmi hmj hmik hmjk hL hsep hsourceA hsourceB hsourceR hsmall ν₁ ν₂ hν₁ hν₂
  let S := (μ.restrict A).prod (μ.restrict B)
  let T := (ν₁ : Measure X).prod (ν₂ : Measure X)
  let K : X×X → ENNReal := fun p => rieszKernel q p.1 p.2
  let G : X×X → ENNReal := fun p => (6 : ENNReal)^q*nearRieszKernel q a p+K p+ENNReal.ofReal ε
  haveI : IsFiniteMeasure S := by dsimp only [S];infer_instance
  haveI : IsProbabilityMeasure T := by dsimp only [T];infer_instance
  have hK : Measurable K := (rieszKernel_continuous q).measurable
  have hnear : Measurable (nearRieszKernel (X := X) q a) := measurable_nearRieszKernel q a
  have hG : Measurable G := ((measurable_const.mul hnear).add hK).add measurable_const
  have hAc : (μ.restrict A) Aᶜ=0 := by rw [Measure.restrict_apply hA.compl];simp
  have hBc : (μ.restrict B) Bᶜ=0 := by rw [Measure.restrict_apply hB.compl];simp
  have hSA : S (A×ˢ B)ᶜ=0 := Measure.measure_prod_compl_eq_zero hAc hBc
  have hTA : T (Metric.closedBall z (mi/(2*L))×ˢ Metric.closedBall w (mj/(2*L)))ᶜ=0 :=
    Measure.measure_prod_compl_eq_zero hν₁ hν₂
  have hJoint : ∀ᵐ p ∂S.prod T,p∈(A×ˢ B)×ˢ
      (Metric.closedBall z (mi/(2*L))×ˢ Metric.closedBall w (mj/(2*L))) :=
    ae_iff.mpr (Measure.measure_prod_compl_eq_zero hSA hTA)
  have hbound : ∀ᵐ p ∂S.prod T,K p.2≤G p.1 := by
    filter_upwards [hJoint] with p hp
    exact hpoint z w p.1.1 p.1.2 p.2.1 p.2.2 mi mj k L hmi hmj hmik hmjk hL hsep
      (hsourceA _ hp.1.1) (hsourceB _ hp.1.2) hp.2.1 hp.2.2
      (hsourceR _ hp.1.1 _ hp.1.2) hsmall
  have hSuniv : S univ=μ A*μ B := by
    dsimp only [S]
    rw [←univ_prod_univ,Measure.prod_prod]
    simp only [Measure.restrict_apply_univ]
  calc
    μ A*μ B*(∫⁻ p,rieszKernel q p.1 p.2 ∂(ν₁ : Measure X).prod (ν₂ : Measure X))=
        ∫⁻ p,K p.2 ∂S.prod T := by
      rw [coupling_lintegral_snd S T K hK,hSuniv]
    _≤∫⁻ p,G p.1 ∂S.prod T := lintegral_mono_ae hbound
    _=∫⁻ p,G p ∂S := coupling_lintegral_fst_probability S T G hG
    _=(6 : ENNReal)^q*(∫⁻ p,nearRieszKernel q a p ∂S)+(∫⁻ p,K p ∂S)+
        ENNReal.ofReal ε*μ A*μ B := by
      have hs : Measurable (fun p : X×X => (6 : ENNReal)^q*nearRieszKernel q a p) :=
        measurable_const.mul hnear
      have hsum : Measurable (fun p : X×X => (6 : ENNReal)^q*nearRieszKernel q a p+K p) :=
        hs.add hK
      dsimp only [G]
      rw [lintegral_add_left hsum,lintegral_add_left hs,
        lintegral_const_mul _ hnear,lintegral_const,hSuniv]
      simp only [mul_assoc]

end HarmonicMeasure.Approximation
