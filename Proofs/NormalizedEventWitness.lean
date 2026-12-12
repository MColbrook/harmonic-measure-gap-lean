module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic

@[expose] public section


/-! Genuine finite event-partition normalization for Section7's first-hit
witness. Measurable disjoint piece events and their actual union precede
normalization. Individual zero masses and total-division edge cases are
retained; no Brownian hitting/matching statement is asserted here. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped BigOperators Topology
namespace HarmonicMeasure.WitnessEntropy
set_option maxHeartbeats 600000
variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
variable (μ : Measure Ω) [IsFiniteMeasure μ]

def normalizedEventPieceWeights (J : I → Set Ω) (H : Set Ω) (i : I) : ℝ :=
  μ.real (J i)/μ.real H

def normalizedEventWitness (J : I → Set Ω) (H A : Set Ω) (i : I) : ℝ :=
  μ.real (A∩J i)/μ.real H

theorem normalizedEventWitness_nonnegative (J : I → Set Ω) (H A : Set Ω) (i : I) :
    0 ≤ normalizedEventWitness μ J H A i := div_nonneg measureReal_nonneg measureReal_nonneg

theorem normalizedEventPieceWeights_nonnegative (J : I → Set Ω) (H : Set Ω) (i : I) :
    0 ≤ normalizedEventPieceWeights μ J H i := div_nonneg measureReal_nonneg measureReal_nonneg

theorem normalizedEventWitness_le_piece (J : I → Set Ω) (H A : Set Ω) (i : I) :
    normalizedEventWitness μ J H A i ≤ normalizedEventPieceWeights μ J H i :=
  div_le_div_of_nonneg_right (measureReal_mono inter_subset_right) measureReal_nonneg

theorem measureReal_finite_piece_union (J : I → Set Ω)
    (hJ : ∀i,MeasurableSet (J i)) (hDisj : Pairwise (fun i j => Disjoint (J i) (J j)))
    (s : Finset I) : μ.real (⋃i∈s,J i)=s.sum (fun i => μ.real (J i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hU : MeasurableSet (⋃j∈s,J j) := MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hJ j
    have hD : Disjoint (J i) (⋃j∈s,J j) := by
      apply Set.disjoint_left.mpr
      intro x hxI hxU
      obtain ⟨j,hxjU⟩ := mem_iUnion.mp hxU
      obtain ⟨hj,hxj⟩ := mem_iUnion.mp hxjU
      have hij : i≠j := fun he => hi (he.symm ▸ hj)
      exact Set.disjoint_left.mp (hDisj hij) hxI hxj
    simp only [Finset.mem_insert,iUnion_iUnion_eq_or_left,Finset.sum_insert hi]
    rw [measureReal_union hD hU (measure_ne_top μ (J i)) (measure_ne_top μ (⋃j∈s,J j)),ih]

theorem normalizedEventPieceWeights_sum (J : I → Set Ω) (H : Set Ω)
    (hJ : ∀i,MeasurableSet (J i)) (hDisj : Pairwise (fun i j => Disjoint (J i) (J j)))
    (hUnion : (⋃i,J i)=H) (hDen : 0 < μ.real H) :
    (∑i,normalizedEventPieceWeights μ J H i)=1 := by
  unfold normalizedEventPieceWeights
  rw [←Finset.sum_div,←measureReal_iUnion_fintype hDisj hJ,hUnion]
  exact div_self hDen.ne'

theorem normalizedEventWitness_sum (J : I → Set Ω) (H A : Set Ω)
    (hJ : ∀i,MeasurableSet (J i)) (hA : MeasurableSet A)
    (hDisj : Pairwise (fun i j => Disjoint (J i) (J j)))
    (hUnion : (⋃i,J i)=H) (hAH : A⊆H) :
    (∑i,normalizedEventWitness μ J H A i)=μ.real A/μ.real H := by
  have hD : Pairwise (fun i j => Disjoint (A∩J i) (A∩J j)) := fun i j hij =>
    (hDisj hij).mono inter_subset_right inter_subset_right
  have hU : (⋃i,A∩J i)=A := by rw [←inter_iUnion,hUnion,inter_eq_left.mpr hAH]
  unfold normalizedEventWitness
  rw [←Finset.sum_div,←measureReal_iUnion_fintype hD (fun i => hA.inter (hJ i)),hU]

theorem normalizedEventWitness_coarse_zero (J : I → Set Ω) (H A : Set Ω) (fine : Finset I)
    (hDisj : Pairwise (fun i j => Disjoint (J i) (J j)))
    (hAF : A⊆⋃i∈fine,J i) (i : I) (hi : i∉fine) : normalizedEventWitness μ J H A i=0 := by
  have hEmpty : A∩J i=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hAF hx.1)
    obtain ⟨hj,hxj⟩ := mem_iUnion.mp hj
    have hji : j≠i := fun he => hi (he ▸ hj)
    exact Set.disjoint_left.mp (hDisj hji) hxj hx.2
  simp only [normalizedEventWitness,hEmpty,measureReal_empty,zero_div]

end HarmonicMeasure.WitnessEntropy
