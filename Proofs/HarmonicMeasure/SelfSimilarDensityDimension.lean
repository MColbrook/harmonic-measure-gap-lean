module

public import HarmonicMeasure.SelfSimilarErgodicDimension
public import HarmonicMeasure.MeasureExactTransport

@[expose] public section


/-!
# Physical exact dimension transported to a genuinely equivalent finite law

Bounded mutual measure domination is explicit. The ergodic coding law's
entropy limit and its physical exact dimension are proved by the imported
SMB/Birkhoff bridge. This module does not construct an equilibrium law or
assert that it satisfies the domination hypotheses.
-/
noncomputable section
open Filter Set Function MeasureTheory
open scoped NNReal ENNReal Topology
namespace HarmonicMeasure.SelfSimilar.SimilaritySystem
open FractalGeometry HarmonicMeasure.Symbolic
variable {I X : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
variable [MetricSpace X] [Nontrivial X] [CompleteSpace X]
variable [TopologicalSpace I] [DiscreteTopology I] [BorelSpace I]
variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable (S : SimilaritySystem I X)

theorem exists_dimension_of_mutual_ergodic_domination
    {ν : Measure (ℕ → I)} [IsProbabilityMeasure ν] (hν : Ergodic shiftPlus ν)
    (μ : Measure X) [IsFiniteMeasure μ] {C D : ℝ} (hC : 0<C) (hD : 0<D)
    (hcode : S.codedMeasure ν ≤ ENNReal.ofReal C • μ)
    (hμ : μ ≤ ENNReal.ofReal D • S.codedMeasure ν) :
    ∃ s : NNReal, (s : ℝ)=futureEntropy ν/S.lyapunov ν ∧
      HarmonicMeasure.IsExactDimensional μ s ∧
      HarmonicMeasure.upperHausdorffDim μ=(s : ℝ≥0∞) := by
  obtain ⟨s,hs,he,_⟩ := S.exists_ergodic_coded_dimension hν
  have hμe := he.of_mutual_domination hC hD hcode hμ
  exact ⟨s,hs,hμe,hμe.upperHausdorffDim_eq⟩

theorem upperHausdorffDim_of_mutual_ergodic_domination
    {ν : Measure (ℕ → I)} [IsProbabilityMeasure ν] (hν : Ergodic shiftPlus ν)
    (μ : Measure X) [IsFiniteMeasure μ] {C D : ℝ} (hC : 0<C) (hD : 0<D)
    (hcode : S.codedMeasure ν ≤ ENNReal.ofReal C • μ)
    (hμ : μ ≤ ENNReal.ofReal D • S.codedMeasure ν) :
    (HarmonicMeasure.upperHausdorffDim μ).toReal=futureEntropy ν/S.lyapunov ν := by
  obtain ⟨s,hs,_,hd⟩ := S.exists_dimension_of_mutual_ergodic_domination hν μ hC hD hcode hμ
  rw [hd]
  simpa only [ENNReal.coe_toReal] using hs

end HarmonicMeasure.SelfSimilar.SimilaritySystem
