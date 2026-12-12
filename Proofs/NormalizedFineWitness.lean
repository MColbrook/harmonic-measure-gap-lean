module

public import NormalizedEventWitness

@[expose] public section


/-! Exact fine-piece mass and mismatch identities for the actual finite
first-hit partition. No individual mass positivity is required. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped BigOperators Topology
namespace HarmonicMeasure.WitnessEntropy
set_option maxHeartbeats 600000
variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
variable (μ : Measure Ω) [IsFiniteMeasure μ]

theorem normalizedEventPieceWeights_fine_sum (J : I → Set Ω) (H : Set Ω)
    (fine : Finset I) (hJ : ∀ i, MeasurableSet (J i))
    (hDisj : Pairwise (fun i j => Disjoint (J i) (J j))) :
    fine.sum (fun i => normalizedEventPieceWeights μ J H i)=
      μ.real (⋃ i∈fine, J i)/μ.real H := by
  unfold normalizedEventPieceWeights
  rw [← Finset.sum_div, ← measureReal_finite_piece_union μ J hJ hDisj fine]

theorem normalizedEventWitness_fine_sum (J : I → Set Ω) (H A : Set Ω)
    (fine : Finset I) (hJ : ∀ i, MeasurableSet (J i)) (hA : MeasurableSet A)
    (hDisj : Pairwise (fun i j => Disjoint (J i) (J j)))
    (hAF : A⊆⋃ i∈fine, J i) :
    fine.sum (fun i => normalizedEventWitness μ J H A i)=μ.real A/μ.real H := by
  have hD : Pairwise (fun i j => Disjoint (A∩J i) (A∩J j)) := fun i j hij =>
    (hDisj hij).mono inter_subset_right inter_subset_right
  have hU : (⋃ i∈fine, A∩J i)=A := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      obtain ⟨_, hxAi⟩ := mem_iUnion.mp hxi
      exact hxAi.1
    · intro hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp (hAF hx)
      obtain ⟨hi, hxi⟩ := mem_iUnion.mp hxi
      exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, hx, hxi⟩⟩
  unfold normalizedEventWitness
  rw [← Finset.sum_div, ← measureReal_finite_piece_union μ (fun i => A∩J i)
    (fun i => hA.inter (hJ i)) hD fine, hU]

theorem normalizedEventWitness_fine_residual (J : I → Set Ω) (H A : Set Ω)
    (fine : Finset I) (hJ : ∀ i, MeasurableSet (J i)) (hA : MeasurableSet A)
    (hDisj : Pairwise (fun i j => Disjoint (J i) (J j)))
    (hAF : A⊆⋃ i∈fine, J i) :
    fine.sum (fun i => normalizedEventPieceWeights μ J H i-
      normalizedEventWitness μ J H A i)=
      μ.real ((⋃ i∈fine, J i)\A)/μ.real H := by
  rw [Finset.sum_sub_distrib,
    normalizedEventPieceWeights_fine_sum μ J H fine hJ hDisj,
    normalizedEventWitness_fine_sum μ J H A fine hJ hA hDisj hAF,
    measureReal_sdiff hAF hA (measure_ne_top μ (⋃ i∈fine, J i))]
  ring

theorem normalizedEventWitness_growth_bound (J : I → Set Ω) (H A : Set Ω) (i : I)
    (C b s d0 : ℝ) (hC : 0 ≤ C) (hb : 0 < b) (hd0 : 0 < d0)
    (hDen : d0 ≤ μ.real H) (hNum : μ.real (A∩J i) ≤ C*b^s) :
    normalizedEventWitness μ J H A i ≤ (C/d0)*b^s := by
  unfold normalizedEventWitness
  calc
    μ.real (A∩J i)/μ.real H ≤ (C*b^s)/μ.real H :=
      div_le_div_of_nonneg_right hNum (le_trans hd0.le hDen)
    _ ≤ (C*b^s)/d0 :=
      div_le_div_of_nonneg_left (mul_nonneg hC (Real.rpow_nonneg hb.le s)) hd0 hDen
    _ = (C/d0)*b^s := by ring

end HarmonicMeasure.WitnessEntropy
