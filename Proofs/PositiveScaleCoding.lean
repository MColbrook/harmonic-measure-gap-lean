module

public import PositiveScaleSystem
public import HarmonicMeasure.SelfSimilarCylinders

@[expose] public section


/-! Actual coding and coded-measure transport for the proved positive-scale
system. Nested-cylinder uniqueness proves the coding identity; attractors,
actual K_w cylinders and arbitrary coded measures follow as genuine images. -/
noncomputable section
open Set Function Metric MeasureTheory
open scoped NNReal ENNReal Topology
namespace HarmonicMeasure.SelfSimilar.SimilaritySystem
variable {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [Nontrivial X] [Fintype I]
variable (S : SimilaritySystem I X) (r : ℝ) (hr : 0 < r)

theorem positiveScale_wordMap_scaled_apply (w : List I) (x : X) :
    (S.positiveScale r hr).wordMap w (r • x)=r • S.wordMap w x := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    change (S.positiveScale r hr).wordMap w ((S.positiveScale r hr).maps i (r • x))=
      r • S.wordMap w (S.maps i x)
    rw [positiveScale_maps_scaled_apply]
    exact ih (S.maps i x)

theorem positiveScale_wordMap_apply (w : List I) (x : X) :
    (S.positiveScale r hr).wordMap w x=r • S.wordMap w (r⁻¹ • x) := by
  have h := S.positiveScale_wordMap_scaled_apply r hr w (r⁻¹ • x)
  simpa only [smul_smul, mul_inv_cancel₀ hr.ne', one_smul] using h

@[simp] theorem positiveScale_wordRatio (w : List I) :
    (S.positiveScale r hr).wordRatio w=S.wordRatio w := by
  simp only [wordRatio, positiveScale_ratio]

@[simp] theorem positiveScale_maxRatio : (S.positiveScale r hr).maxRatio=S.maxRatio := by
  simp only [maxRatio, positiveScale_ratio]

theorem positiveScale_wordMap_image (w : List I) (A : Set X) :
    (S.positiveScale r hr).wordMap w '' ((fun x : X => r • x) '' A)=
      (fun x : X => r • x) '' (S.wordMap w '' A) := by
  ext y
  constructor
  · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨S.wordMap w x, ⟨x, hx, rfl⟩, (S.positiveScale_wordMap_scaled_apply r hr w x).symm⟩
  · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨r • x, ⟨x, hx, rfl⟩, S.positiveScale_wordMap_scaled_apply r hr w x⟩

theorem positiveScale_cylinderSet (w : List I) :
    (S.positiveScale r hr).cylinderSet w=(fun x : X => r • x) '' S.cylinderSet w :=
  S.positiveScale_wordMap_image r hr w S.carrier

variable [CompleteSpace X]

theorem positiveScale_coding (code : ℕ → I) :
    (S.positiveScale r hr).coding code=r • S.coding code := by
  symm
  apply (S.positiveScale r hr).coding_unique code
  intro n
  rw [positiveScale_cylinderSet]
  exact ⟨S.coding code, S.coding_mem code n, rfl⟩

theorem positiveScale_attractor :
    (S.positiveScale r hr).attractor=(fun x : X => r • x) '' S.attractor := by
  ext y
  constructor
  · rintro ⟨code, rfl⟩
    exact ⟨S.coding code, ⟨code, rfl⟩, (S.positiveScale_coding r hr code).symm⟩
  · rintro ⟨x, ⟨code, rfl⟩, rfl⟩
    exact ⟨code, S.positiveScale_coding r hr code⟩

theorem positiveScale_attractorCylinder (w : List I) :
    (S.positiveScale r hr).attractorCylinder w=
      (fun x : X => r • x) '' S.attractorCylinder w := by
  change (S.positiveScale r hr).wordMap w '' (S.positiveScale r hr).attractor=
    (fun x : X => r • x) '' (S.wordMap w '' S.attractor)
  rw [positiveScale_attractor]
  exact S.positiveScale_wordMap_image r hr w S.attractor

variable [TopologicalSpace I] [DiscreteTopology I] [MeasurableSpace I] [BorelSpace I]
  [MeasurableSpace X] [BorelSpace X]

theorem positiveScale_codedMeasure (ν : Measure (ℕ → I)) :
    (S.positiveScale r hr).codedMeasure ν=Measure.map (fun x : X => r • x) (S.codedMeasure ν) := by
  have hFun : (S.positiveScale r hr).coding=(fun x : X => r • x) ∘ S.coding :=
    funext (fun code => S.positiveScale_coding r hr code)
  unfold codedMeasure
  rw [Measure.map_map (by fun_prop : Measurable (fun x : X => r • x)) S.coding_continuous.measurable]
  rw [hFun]

theorem positiveScale_codedMeasure_attractorCylinder (ν : Measure (ℕ → I)) (w : List I) :
    (S.positiveScale r hr).codedMeasure ν ((S.positiveScale r hr).attractorCylinder w)=
      S.codedMeasure ν (S.attractorCylinder w) := by
  rw [(S.positiveScale r hr).codedMeasure_attractorCylinder, S.codedMeasure_attractorCylinder]

end HarmonicMeasure.SelfSimilar.SimilaritySystem
