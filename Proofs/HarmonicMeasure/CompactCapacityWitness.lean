module

public import HarmonicMeasure.CapacityBallBound
public import NewtonianEquilibrium

@[expose] public section


/-! Genuine compact-set capacity witnesses transported into a containing set.
A positive lower capacity value produces an actual carried probability and
an actual upper energy bound. Empty compact sets are handled explicitly. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Potential

 theorem exists_carried_probability_energy_le_of_capacity (d : ℕ) (hd : 3≤d)
    (E A : Set (Euclidean d)) (hA : IsCompact A) (hAE : A⊆E)
    (C : ℝ≥0∞) (hC : 0<C) (hcap : C≤newtonianCapacityOn d A) :
    ∃ ν : ProbabilityMeasure E,
      (ν : Measure E) (Subtype.val ⁻¹' A)ᶜ=0 ∧
        weightedRieszEnergy (newtonianCoefficient d) (d-2) (ν : Measure E)≤C⁻¹ := by
  have hne : A.Nonempty := nonempty_of_newtonianCapacityOn_ne_zero d A (hC.trans_le hcap).ne'
  letI : CompactSpace A := isCompact_iff_compactSpace.mp hA
  letI : Nonempty A := hne.to_subtype
  let ρ : ProbabilityMeasure A := rieszEquilibrium (d-2)
  let f : A → E := fun x => ⟨x.1,hAE x.2⟩
  have hf : Isometry f := fun _ _ => rfl
  let ν : ProbabilityMeasure E := ρ.map f
  refine ⟨ν,?_,?_⟩
  · change (Measure.map f (ρ : Measure A)) (Subtype.val ⁻¹' A)ᶜ=0
    rw [Measure.map_apply hf.continuous.measurable
      (hA.isClosed.preimage continuous_subtype_val).measurableSet.compl]
    have heq : f ⁻¹' (Subtype.val ⁻¹' A)ᶜ=∅ := by
      ext x
      constructor
      · intro hx
        exact False.elim (hx (show (f x).val∈A from x.2))
      · intro hx
        exact False.elim hx
    rw [heq,measure_empty]
  · change weightedRieszEnergy (newtonianCoefficient d) (d-2)
      (Measure.map f (ρ : Measure A))≤C⁻¹
    calc
      _ = weightedRieszEnergy (newtonianCoefficient d) (d-2) (ρ : Measure A) :=
        weightedRieszEnergy_map_isometry _ _ f hf ρ
      _ = (newtonianCapacityOn d A)⁻¹ := by
        rw [weightedEquilibrium_energy]
        simp only [newtonianCapacityOn,weightedRieszCapacity,inv_inv]
      _ ≤ C⁻¹ := ENNReal.inv_le_inv.mpr hcap

end HarmonicMeasure.Potential
