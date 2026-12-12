module

public import HarmonicMeasure.SelfSimilarMeasureCoding

@[expose] public section


/-! A genuine carrier extension preserves the physical coding when its
maps are unchanged and the old carrier is contained in the new carrier.
This follows from actual cylinder containment and coding uniqueness, not
from treating different carrier-cylinder definitions as identical. -/
noncomputable section
open Set Filter Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.SelfSimilar.SimilaritySystem
variable {I X : Type*} [Fintype I] [MetricSpace X] [Nontrivial X] [CompleteSpace X]

theorem wordMap_eq_of_maps_eq (S T : SimilaritySystem I X) (hMaps : S.maps=T.maps)
    (w : List I) : S.wordMap w=T.wordMap w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change (S.wordMap w).comp (S.maps i)=(T.wordMap w).comp (T.maps i)
    rw [ih,hMaps]

theorem coding_eq_of_carrier_extension (S T : SimilaritySystem I X)
    (hMaps : S.maps=T.maps) (hCarrier : S.carrier⊆T.carrier) (x : ℕ → I) :
    S.coding x=T.coding x := by
  apply T.coding_unique x
  intro n
  obtain ⟨y,hy,hxy⟩ := S.coding_mem x n
  refine ⟨y,hCarrier hy,?_⟩
  rw [←wordMap_eq_of_maps_eq S T hMaps (PiNat.res x n)]
  exact hxy

theorem attractor_eq_of_carrier_extension (S T : SimilaritySystem I X)
    (hMaps : S.maps=T.maps) (hCarrier : S.carrier⊆T.carrier) : S.attractor=T.attractor := by
  have hCodes : S.coding=T.coding := funext (coding_eq_of_carrier_extension S T hMaps hCarrier)
  change Set.range S.coding=Set.range T.coding
  exact congrArg Set.range hCodes

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [MeasurableSpace I] [TopologicalSpace I] [DiscreteTopology I] [BorelSpace I]

theorem codedMeasure_eq_of_carrier_extension (S T : SimilaritySystem I X)
    (hMaps : S.maps=T.maps) (hCarrier : S.carrier⊆T.carrier) (ρ : Measure (ℕ → I)) :
    S.codedMeasure ρ=T.codedMeasure ρ := by
  have hCodes : S.coding=T.coding := funext (coding_eq_of_carrier_extension S T hMaps hCarrier)
  change ρ.map S.coding=ρ.map T.coding
  exact congrArg (fun f => ρ.map f) hCodes

end HarmonicMeasure.SelfSimilar.SimilaritySystem
