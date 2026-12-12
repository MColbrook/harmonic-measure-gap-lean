module

public import HarmonicMeasure.SelfSimilarGeometry

@[expose] public section


/-!
# The actual self-similar cylinder K_w

The carrier-cylinder prefix test is connected explicitly to the manuscript
cylinder K_w = S_w(K). Its intersection identity, contraction diameter and
actual coded-measure mass are proved, not identified by convention.
-/

noncomputable section
open Set Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.SelfSimilar.SimilaritySystem
variable {I X : Type*} [Fintype I] [MetricSpace X] [Nontrivial X] [CompleteSpace X]
variable (S : SimilaritySystem I X)

/-- Prefix an entire reversed finite word, in PiNat's convention. -/
def prefixWord : List I → (ℕ → I) → (ℕ → I)
  | [], x => x
  | i :: w, x => prefixWord w (prepend i x)

theorem coding_prefixWord (w : List I) (x : ℕ → I) :
    S.coding (prefixWord w x) = S.wordMap w (S.coding x) := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    rw [prefixWord, ih, S.coding_prepend]
    rfl

/-- The manuscript's K_w, with the attractor itself as the source set. -/
def attractorCylinder (w : List I) : Set X := S.wordMap w '' S.attractor

/-- The exact identity linking the carrier-cylinder construction to the paper's K_w. -/
theorem attractor_inter_cylinderSet (w : List I) :
    S.attractor ∩ S.cylinderSet w = S.attractorCylinder w := by
  ext y
  constructor
  · rintro ⟨⟨x, rfl⟩, hx⟩
    have hw := (S.coding_mem_cylinder_iff x w).mp hx
    refine ⟨S.coding (codeTail w.length x), ⟨codeTail w.length x, rfl⟩, ?_⟩
    simpa only [hw] using (S.coding_eq_wordMap_tail x w.length).symm
  · rintro ⟨z, ⟨x, rfl⟩, rfl⟩
    exact ⟨⟨prefixWord w x, S.coding_prefixWord w x⟩,
      S.coding x, S.coding_mem_carrier x, rfl⟩

theorem attractorCylinder_diam (w : List I) :
    Metric.diam (S.attractorCylinder w) = (S.wordRatio w : ℝ)*Metric.diam S.attractor := by
  rw [attractorCylinder, Dilation.diam_image (f := S.wordMap w), S.wordMap_ratio]

variable [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I] [MeasurableSpace X] [BorelSpace X]

theorem attractorCylinder_compact (w : List I) : IsCompact (S.attractorCylinder w) :=
  S.attractor_compact.image (Dilation.lipschitzWith (f := S.wordMap w)).continuous

/-- The paper's actual K_w has exactly the literal symbolic-prefix mass. -/
theorem codedMeasure_attractorCylinder (ν : Measure (ℕ → I)) (w : List I) :
    S.codedMeasure ν (S.attractorCylinder w) = ν {x | PiNat.res x w.length = w} := by
  rw [codedMeasure, Measure.map_apply S.coding_continuous.measurable
    (S.attractorCylinder_compact w).isClosed.measurableSet]
  congr 1
  ext x
  rw [← S.attractor_inter_cylinderSet]
  have hx : S.coding x ∈ S.attractor := ⟨x, rfl⟩
  simp only [mem_preimage, mem_inter_iff, hx, true_and, S.coding_mem_cylinder_iff,
    Set.mem_ofPred_eq]

end HarmonicMeasure.SelfSimilar.SimilaritySystem

