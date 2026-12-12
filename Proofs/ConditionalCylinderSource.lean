module

public import AnnularCylinderMass
public import HarmonicMeasure.SelfSimilarMeasureCoding

@[expose] public section


/-! Literal conditional cylinder sources. The unnormalized source is the
pushforward of the actual restricted symbolic measure by the actual tail
coding. Its image under the actual word map is the literal restricted
spatial source. Normalization is performed only at positive cylinder mass. -/
noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.SelfSimilar
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Annular

variable {I X : Type*} [Fintype I] [MetricSpace X] [Nontrivial X] [CompleteSpace X]
  [TopologicalSpace I] [DiscreteTopology I] [MeasurableSpace I] [BorelSpace I]
  [MeasurableSpace X] [BorelSpace X]
variable (S : SimilaritySystem I X)

def cylinderTailSource (ν : Measure (ℕ → I)) (w : List I) : Measure X :=
  (ν.restrict (symbolicCylinder w)).map (fun x => S.coding (SimilaritySystem.codeTail w.length x))

def conditionalCylinderSource (ν : Measure (ℕ → I)) (w : List I) : Measure X :=
  (ν (symbolicCylinder w))⁻¹ • cylinderTailSource S ν w

theorem measurable_tailCoding (w : List I) :
    Measurable (fun x => S.coding (SimilaritySystem.codeTail w.length x)) := by
  apply S.coding_continuous.measurable.comp
  exact Measurable.of_eval fun k => measurable_pi_apply (w.length+k)

theorem cylinderTailSource_carried (ν : Measure (ℕ → I)) (w : List I) :
    cylinderTailSource S ν w S.attractorᶜ=0 := by
  rw [cylinderTailSource,Measure.map_apply (measurable_tailCoding S w)
    S.attractor_compact.isClosed.measurableSet.compl]
  have he : (fun x => S.coding (SimilaritySystem.codeTail w.length x)) ⁻¹' S.attractorᶜ=∅ := by
    ext x
    simp only [mem_preimage,mem_compl_iff,mem_empty_iff_false,iff_false,not_not]
    exact ⟨_,rfl⟩
  rw [he,measure_empty]

theorem cylinderTailSource_mass (ν : Measure (ℕ → I)) (w : List I) :
    cylinderTailSource S ν w univ=ν (symbolicCylinder w) := by
  rw [cylinderTailSource,Measure.map_apply (measurable_tailCoding S w) MeasurableSet.univ]
  simp

theorem cylinderTailSource_pushforward (ν : Measure (ℕ → I)) (w : List I) :
    (cylinderTailSource S ν w).map (S.wordMap w)=
      (S.codedMeasure ν).restrict (S.attractorCylinder w) := by
  have hw : Measurable (S.wordMap w) := (Dilation.lipschitzWith (f := S.wordMap w)).continuous.measurable
  have hc : S.coding ⁻¹' S.attractorCylinder w=symbolicCylinder w := by
    ext x
    rw [←S.attractor_inter_cylinderSet]
    have hx : S.coding x∈S.attractor := ⟨x,rfl⟩
    simpa only [mem_preimage,mem_inter_iff,hx,true_and,symbolicCylinder,mem_ofPred_eq] using
      S.coding_mem_cylinder_iff x w
  rw [SimilaritySystem.codedMeasure,Measure.restrict_map S.coding_continuous.measurable
    (S.attractorCylinder_compact w).isClosed.measurableSet,hc,cylinderTailSource,
    Measure.map_map hw (measurable_tailCoding S w)]
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem (symbolicCylinder_measurable S w)] with x hx
  change S.wordMap w (S.coding (SimilaritySystem.codeTail w.length x))=S.coding x
  have he := S.coding_eq_wordMap_tail x w.length
  rw [show PiNat.res x w.length=w from hx] at he
  exact he.symm

theorem conditionalCylinderSource_probability (ν : Measure (ℕ → I)) [IsFiniteMeasure ν]
    (w : List I) (hp : ν (symbolicCylinder w)≠0) :
    IsProbabilityMeasure (conditionalCylinderSource S ν w) := by
  constructor
  rw [conditionalCylinderSource,Measure.smul_apply,cylinderTailSource_mass]
  exact ENNReal.inv_mul_cancel hp (measure_ne_top ν _)

theorem conditionalCylinderSource_carried (ν : Measure (ℕ → I)) (w : List I) :
    conditionalCylinderSource S ν w S.attractorᶜ=0 := by
  rw [conditionalCylinderSource,Measure.smul_apply,cylinderTailSource_carried,smul_zero]

theorem conditionalCylinderSource_pushforward (ν : Measure (ℕ → I)) (w : List I) :
    (conditionalCylinderSource S ν w).map (S.wordMap w)=
      (ν (symbolicCylinder w))⁻¹ • (S.codedMeasure ν).restrict (S.attractorCylinder w) := by
  rw [conditionalCylinderSource,Measure.map_smul _
    ((Dilation.lipschitzWith (f := S.wordMap w)).continuous.measurable.aemeasurable),
    cylinderTailSource_pushforward]

theorem conditionalCylinderSource_actual_mass (ν : Measure (ℕ → I)) (w : List I) :
    conditionalCylinderSource S ν w=
      (S.codedMeasure ν (S.attractorCylinder w))⁻¹ • cylinderTailSource S ν w := by
  rw [S.codedMeasure_attractorCylinder]
  rfl

end HarmonicMeasure.Annular
