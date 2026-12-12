module

public import HarmonicMeasure.BernoulliRieszScaling
public import HarmonicMeasure.BernoulliWordGeometry
public import HarmonicMeasure.BernoulliLayerMeasure

@[expose] public section


/-! The genuine product-integral Riesz energy is transported by the actual
coding and Dilation maps. All identities keep the extended-real diagonal. -/
noncomputable section
set_option maxHeartbeats 1500000
open Filter Set Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Potential
variable {α β : Type*} [MetricSpace α] [MeasurableSpace α] [BorelSpace α]
  [SecondCountableTopology α] [MetricSpace β] [MeasurableSpace β] [BorelSpace β]
  [SecondCountableTopology β]

theorem rieszEnergy_map_dilation (q : ℕ) (f : α →ᵈ β) (μ : Measure α) [SFinite μ] :
    rieszEnergy q (μ.map f)=((Dilation.ratio f : ℝ≥0∞)^q)⁻¹*rieszEnergy q μ := by
  have hf : Measurable f := (Dilation.lipschitzWith (f := f)).continuous.measurable
  have hP : Measurable (Prod.map f f) :=
    (hf.comp measurable_fst).prodMk (hf.comp measurable_snd)
  unfold rieszEnergy
  rw [Measure.map_prod_map μ μ hf hf,
    lintegral_map (rieszKernel_continuous (α := β) q).measurable hP]
  calc
    _ = ∫⁻ z : α×α,((Dilation.ratio f : ℝ≥0∞)^q)⁻¹*rieszKernel q z.1 z.2 ∂μ.prod μ := by
      apply lintegral_congr
      intro z
      exact rieszKernel_dilation q f z.1 z.2
    _ = _ := lintegral_const_mul _ (rieszKernel_continuous (α := α) q).measurable

end HarmonicMeasure.Potential
namespace HarmonicMeasure.SelfSimilar.SimilaritySystem
open HarmonicMeasure.Symbolic HarmonicMeasure.Potential
variable {I X : Type*} [Fintype I] [MetricSpace X] [Nontrivial X] [CompleteSpace X]
variable [TopologicalSpace I] [DiscreteTopology I] [MeasurableSpace I] [BorelSpace I]
variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable (S : SimilaritySystem I X)

def codingRieszKernel (q : ℕ) (z : (ℕ → I)×(ℕ → I)) : ℝ≥0∞ :=
  rieszKernel q (S.coding z.1) (S.coding z.2)

theorem measurable_codingRieszKernel (q : ℕ) : Measurable (S.codingRieszKernel q) :=
  (rieszKernel_continuous (α := X) q).measurable.comp
    ((S.coding_continuous.measurable.comp measurable_fst).prodMk
      (S.coding_continuous.measurable.comp measurable_snd))

theorem rieszEnergy_codedMeasure (q : ℕ) (ρ : Measure (ℕ → I)) [SFinite ρ] :
    rieszEnergy q (S.codedMeasure ρ)=∫⁻ z,S.codingRieszKernel q z ∂ρ.prod ρ := by
  unfold rieszEnergy codedMeasure
  rw [Measure.map_prod_map ρ ρ S.coding_continuous.measurable S.coding_continuous.measurable]
  exact lintegral_map (rieszKernel_continuous (α := X) q).measurable
    ((S.coding_continuous.measurable.comp measurable_fst).prodMk
      (S.coding_continuous.measurable.comp measurable_snd))

theorem codingRieszKernel_prefix (q : ℕ) {n : ℕ} (w : Fin n → I)
    (z : (ℕ → I)×(ℕ → I)) :
    S.codingRieszKernel q (pairPrefixMap w z)=
      (((S.wordRatio (wordOfBlock w) : NNReal) : ℝ≥0∞)^q)⁻¹*S.codingRieszKernel q z := by
  change rieszKernel q (S.coding (prefixConcat w z.1)) (S.coding (prefixConcat w z.2))=_
  rw [S.coding_prefixConcat,S.coding_prefixConcat,rieszKernel_dilation,S.wordMap_ratio]
  rfl

end HarmonicMeasure.SelfSimilar.SimilaritySystem
