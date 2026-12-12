module

public import HarmonicMeasure.BernoulliRieszScaling
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section


/-! Minimal actual product-energy transport for a measurable map with a
genuine scaled-edistance equation. This generalizes the first proof of
BernoulliEnergyKernel.rieszEnergy_map_dilation (this project's separately
reviewed AI proof), without importing its symbolic coding/layer closure or
redeclaring the frozen qualified name. Infinite diagonal and q=0 remain. -/
noncomputable section
open Set Function MeasureTheory
open scoped ENNReal NNReal
namespace HarmonicMeasure.Potential
variable {α β : Type*} [MetricSpace α] [MeasurableSpace α] [BorelSpace α]
  [SecondCountableTopology α] [MetricSpace β] [MeasurableSpace β] [BorelSpace β]
  [SecondCountableTopology β]

theorem rieszEnergy_map_edist_scaled (q : ℕ) (f : α → β) (hf : Measurable f)
    (r : NNReal) (hr : r≠0) (hdist : ∀ x y,edist (f x) (f y)=(r : ENNReal)*edist x y)
    (μ : Measure α) [SFinite μ] :
    rieszEnergy q (μ.map f)=((r : ENNReal)^q)⁻¹*rieszEnergy q μ := by
  have hP : Measurable (Prod.map f f) :=
    (hf.comp measurable_fst).prodMk (hf.comp measurable_snd)
  unfold rieszEnergy
  rw [Measure.map_prod_map μ μ hf hf,
    lintegral_map (rieszKernel_continuous (α := β) q).measurable hP]
  calc
    _ = ∫⁻ z : α×α,((r : ENNReal)^q)⁻¹*rieszKernel q z.1 z.2 ∂μ.prod μ := by
      apply lintegral_congr
      intro z
      exact rieszKernel_edist_scaled q f r hr hdist z.1 z.2
    _ = _ := lintegral_const_mul _ (rieszKernel_continuous (α := α) q).measurable

end HarmonicMeasure.Potential
