module

public import HarmonicMeasure.SelfSimilarGeometry
public import HarmonicMeasure.SelfSimilarMeasureCoding
public import FractalGeometry.Symbolic.SequenceTopology

@[expose] public section


/-! Exact actual spatial word images versus prefix/tail Borel events. No
symbolic law is assumed: the law is the proved comap of the coding embedding.
Word lists retain PiNat.res's explicit reversed-list convention. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal Topology
namespace HarmonicMeasure.SelfSimilar.SimilaritySystem
open FractalGeometry
variable {I X : Type*} [Fintype I] [MetricSpace X] [Nontrivial X] [CompleteSpace X]
variable [TopologicalSpace I] [DiscreteTopology I] [MeasurableSpace I] [BorelSpace I]
variable [MeasurableSpace X] [BorelSpace X]
variable (S : SimilaritySystem I X)

theorem codeTail_eq_iterate_shift (n : ℕ) (y : ℕ → I) : codeTail n y=shiftPlus^[n] y := by
  funext k
  simp [codeTail,iterate_shiftPlus_apply,Nat.add_comm]

theorem coding_mem_word_image_iff (A : Set X) (hAK : A⊆S.attractor)
    (w : List I) (y : ℕ → I) :
    S.coding y∈S.wordMap w '' A ↔
      PiNat.res y w.length=w ∧ S.coding (codeTail w.length y)∈A := by
  have hAC : A⊆S.carrier := by
    intro a ha
    obtain ⟨x,rfl⟩ := hAK ha
    exact S.coding_mem_carrier x
  constructor
  · rintro ⟨a,ha,hmap⟩
    have hp := (S.coding_mem_cylinder_iff y w).mp ⟨a,hAC ha,hmap⟩
    have hf := S.coding_eq_wordMap_tail y w.length
    rw [hp] at hf
    have heq : a=S.coding (codeTail w.length y) :=
      Dilation.injective (f := S.wordMap w) (hmap.trans hf)
    exact ⟨hp,heq ▸ ha⟩
  · rintro ⟨hp,ht⟩
    refine ⟨S.coding (codeTail w.length y),ht,?_⟩
    have hf := S.coding_eq_wordMap_tail y w.length
    rw [hp] at hf
    exact hf.symm

theorem codedMeasure_word_image (rho : Measure (ℕ → I)) (A : Set X)
    (hAK : A⊆S.attractor) (w : List I) :
    S.codedMeasure rho (S.wordMap w '' A)=
      rho ({y | PiNat.res y w.length=w} ∩ (fun y => S.coding (codeTail w.length y)) ⁻¹' A) := by
  rw [codedMeasure,S.coding_measurableEmbedding.map_apply]
  congr 1
  ext y
  exact S.coding_mem_word_image_iff A hAK w y

theorem symbolicMeasure_coding_image (μ : Measure X) (hfull : μ S.attractorᶜ=0)
    (D : Set (ℕ → I)) : μ (S.coding '' D)=S.symbolicMeasure μ D := by
  calc
    _ = S.codedMeasure (S.symbolicMeasure μ) (S.coding '' D) :=
      (congrArg (fun η : Measure X => η (S.coding '' D)) (S.codedMeasure_symbolicMeasure μ hfull)).symm
    _ = _ := by
      rw [codedMeasure,S.coding_measurableEmbedding.map_apply,
        Set.preimage_image_eq _ S.coding_injective]

theorem symbolicMeasure_word_coding_image (μ : Measure X) (hfull : μ S.attractorᶜ=0)
    (w : List I) (D : Set (ℕ → I)) :
    μ (S.wordMap w '' (S.coding '' D))=
      S.symbolicMeasure μ ({y | PiNat.res y w.length=w} ∩ shiftPlus^[w.length] ⁻¹' D) := by
  have hAK : S.coding '' D⊆S.attractor := by
    rintro a ⟨x,hx,rfl⟩
    exact mem_range_self x
  calc
    _ = S.codedMeasure (S.symbolicMeasure μ) (S.wordMap w '' (S.coding '' D)) :=
      (congrArg (fun η : Measure X => η (S.wordMap w '' (S.coding '' D)))
        (S.codedMeasure_symbolicMeasure μ hfull)).symm
    _ = S.symbolicMeasure μ ({y | PiNat.res y w.length=w} ∩
        (fun y => S.coding (codeTail w.length y)) ⁻¹' (S.coding '' D)) :=
      S.codedMeasure_word_image _ _ hAK w
    _ = _ := by
      congr 1
      ext y
      simp only [mem_inter_iff,mem_ofPred_eq,mem_preimage]
      apply and_congr_right
      intro hp
      rw [codeTail_eq_iterate_shift]
      constructor
      · rintro ⟨z,hz,heq⟩
        exact S.coding_injective heq ▸ hz
      · intro hz
        exact ⟨_,hz,rfl⟩

end HarmonicMeasure.SelfSimilar.SimilaritySystem
