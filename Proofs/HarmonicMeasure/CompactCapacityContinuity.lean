module

public import HarmonicMeasure.CompactCapacityWitness
public import HarmonicMeasure.CompactProbabilitySupport
public import EnergySemicontinuity

@[expose] public section


/-! Continuity from above for the actual Newtonian inverse-energy capacity.
The compact intersection argument uses actual carried probabilities, actual
weak compactness and actual lower semicontinuity of the singular energy. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Potential

 theorem exists_probability_carried_iInter_energy_le (d : ℕ) (hd : 3≤d)
    (E : Set (Euclidean d)) (hE : IsCompact E) (K : ℕ → Set (Euclidean d))
    (hK : ∀ n,IsCompact (K n)) (hKE : ∀ n,K n⊆E) (hmono : Antitone K)
    (C : ℝ≥0∞) (hC : 0<C) (hcap : ∀ n,C≤newtonianCapacityOn d (K n)) :
    ∃ ν : ProbabilityMeasure E,
      (ν : Measure E) (Subtype.val ⁻¹' (⋂ n,K n))ᶜ=0 ∧
        weightedRieszEnergy (newtonianCoefficient d) (d-2) (ν : Measure E)≤C⁻¹ := by
  letI : CompactSpace E := isCompact_iff_compactSpace.mp hE
  let S : ℕ → Set (ProbabilityMeasure E) := fun n =>
    {ν | (ν : Measure E) (Subtype.val ⁻¹' K n)ᶜ=0 ∧
      weightedRieszEnergy (newtonianCoefficient d) (d-2) (ν : Measure E)≤C⁻¹}
  have hclosed (n : ℕ) : IsClosed (S n) :=
    (isClosed_probabilities_carried (Subtype.val ⁻¹' K n)
      ((hK n).isClosed.preimage continuous_subtype_val)).inter
      ((lowerSemicontinuous_weightedRieszEnergy (newtonianCoefficient d)
        (newtonianCoefficient_ne_top d hd) (d-2)).isClosed_preimage C⁻¹)
  have hnonempty (n : ℕ) : (S n).Nonempty :=
    exists_carried_probability_energy_le_of_capacity d hd E (K n) (hK n) (hKE n) C hC (hcap n)
  have hdecrease (n : ℕ) : S (n+1)⊆S n := by
    intro ν hν
    refine ⟨?_,hν.2⟩
    exact measure_mono_null (compl_subset_compl.mpr (preimage_mono (hmono (by omega)))) hν.1
  obtain ⟨ν,hν⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S hdecrease hnonempty (hclosed 0).isCompact hclosed
  refine ⟨ν,?_,(mem_iInter.mp hν 0).2⟩
  rw [preimage_iInter,compl_iInter]
  exact measure_iUnion_null (fun n => (mem_iInter.mp hν n).1)

 theorem newtonianCapacityOn_iInter_eq_iInf (d : ℕ) (hd : 3≤d)
    (E : Set (Euclidean d)) (hE : IsCompact E) (K : ℕ → Set (Euclidean d))
    (hK : ∀ n,IsCompact (K n)) (hKE : ∀ n,K n⊆E) (hmono : Antitone K) :
    newtonianCapacityOn d (⋂ n,K n)=⨅ n,newtonianCapacityOn d (K n) := by
  apply le_antisymm
  · exact le_iInf (fun n => newtonianCapacityOn_mono d (iInter_subset K n))
  · let C : ℝ≥0∞ := ⨅ n,newtonianCapacityOn d (K n)
    by_cases hz : C=0
    · change C≤_
      rw [hz]
      positivity
    have hC : 0<C := pos_iff_ne_zero.mpr hz
    obtain ⟨ν,hcarry,henergy⟩ := exists_probability_carried_iInter_energy_le
      d hd E hE K hK hKE hmono C hC (fun n => iInf_le _ n)
    let μ : ProbabilityMeasure (Euclidean d) := ν.map Subtype.val
    have hclosed : IsClosed (⋂ n,K n) := isClosed_iInter (fun n => (hK n).isClosed)
    have hμcarry : (μ : Measure (Euclidean d)) (⋂ n,K n)ᶜ=0 := by
      change (Measure.map Subtype.val (ν : Measure E)) (⋂ n,K n)ᶜ=0
      rw [Measure.map_apply continuous_subtype_val.measurable hclosed.measurableSet.compl]
      exact hcarry
    have hμenergy : newtonianEnergy d (μ : Measure (Euclidean d))≤C⁻¹ := by
      change weightedRieszEnergy (newtonianCoefficient d) (d-2)
        (Measure.map Subtype.val (ν : Measure E))≤_
      rw [weightedRieszEnergy_map_isometry _ _ (Subtype.val : E → Euclidean d) (fun _ _ => rfl)]
      exact henergy
    have hfirst : C≤(newtonianEnergy d (μ : Measure (Euclidean d)))⁻¹ := by
      simpa only [inv_inv] using ENNReal.inv_le_inv.mpr hμenergy
    have hminimum := newtonianMinimum_le_energy_of_supported d (⋂ n,K n)
      hclosed.measurableSet μ hμcarry
    have hlast : (newtonianEnergy d (μ : Measure (Euclidean d)))⁻¹≤newtonianCapacityOn d (⋂ n,K n) := by
      simpa only [inv_inv] using ENNReal.inv_le_inv.mpr hminimum
    exact hfirst.trans hlast

end HarmonicMeasure.Potential
