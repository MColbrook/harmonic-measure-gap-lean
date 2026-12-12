module

public import HarmonicMeasure.BufferedTrimming
public import HarmonicMeasure.PhysicalCapacityBuffers

@[expose] public section


/-! Quantitative retained mass for the constructed actual capacity buffers. -/
noncomputable section
open Filter Set Function MeasureTheory
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
variable {X : Type*} [MeasurableSpace X]

 theorem measure_bufferTrim_compl_le_of_bound (μ : Measure X) (J N : ℕ)
    (F G : Set X) (U W : Fin J → Set X) (hcover : G⊆⋃ i,U i)
    (hmass : ∀ i,μ (W i\U i)≤ENNReal.ofReal (2/(N : ℝ))) :
    μ (F\bufferTrim J F U W)≤μ (F\G)+ENNReal.ofReal (2*(J : ℝ)/(N : ℝ)) := by
  have hnonneg : (0 : ℝ)≤2/(N : ℝ) := div_nonneg (by norm_num) (Nat.cast_nonneg _)
  have hsum : (∑ i,μ (W i\U i))≤ENNReal.ofReal (2*(J : ℝ)/(N : ℝ)) := by
    calc
      _≤∑ _i : Fin J,ENNReal.ofReal (2/(N : ℝ)) := Finset.sum_le_sum (fun i _ => hmass i)
      _=ENNReal.ofReal (∑ _i : Fin J,2/(N : ℝ)) :=
        (ENNReal.ofReal_sum_of_nonneg (fun _ _ => hnonneg)).symm
      _=ENNReal.ofReal (2*(J : ℝ)/(N : ℝ)) := by
        congr 1
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        ring
  exact (measure_bufferTrim_compl_le μ J F G U W hcover).trans (add_le_add le_rfl hsum)

 theorem bufferTrim_first_classes (J : ℕ) (F : Set X) (hF : MeasurableSet F)
    (U W : Fin J → Set X) (hU : ∀ i,MeasurableSet (U i))
    (hW : ∀ i,MeasurableSet (W i)) :
    (∀ i,MeasurableSet (leastCoverClass J (bufferTrim J F U W) U i)) ∧
      Pairwise (Disjoint on (leastCoverClass J (bufferTrim J F U W) U)) ∧
      (⋃ i,leastCoverClass J (bufferTrim J F U W) U i)=bufferTrim J F U W ∧
      ∀ i x,x∈leastCoverClass J (bufferTrim J F U W) U i →
        x∈F ∧ x∈U i ∧ ∀ j : Fin J,j < i → x∉W j := by
  have htrim := measurableSet_bufferTrim J F hF U W hU hW
  refine ⟨fun i => measurableSet_leastCoverClass J _ htrim U hU i,
    leastCoverClass_pairwise J _ U,leastCoverClass_union J _ U (fun x hx => hx.1.2),?_⟩
  intro i x hx
  exact ⟨hx.1.1.1.1,hx.1.2,fun j hji => leastCoverClass_outside_earlier_outer J F U W i j hji x hx⟩

end HarmonicMeasure.Approximation
