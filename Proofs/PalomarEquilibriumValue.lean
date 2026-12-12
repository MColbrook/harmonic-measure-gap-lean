module

public import PalomarCapacityContract
public import CodedCanonicalPrefix

@[expose] public section

set_option backward.proofsInPublic true


/-! The two requirements of the compact equilibrium contract are discharged by
the actual compact Riesz minimizer. Its ambient pushforward is identified with
the separately constructed canonical Newtonian probability by uniqueness. -/
noncomputable section
open Set MeasureTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology
namespace PalomarHarmonic

theorem coefficient_eq_native (d : ℕ) : coefficient d = newtonianCoefficient d := rfl
theorem capacity_eq_native (d : ℕ) (K : Set (E d)) :
    capacity d K = newtonianCapacityOn d K := rfl
theorem energy_eq_native (d : ℕ) (μ : Measure (E d)) :
    energy d μ = newtonianEnergy d μ := rfl

abbrev equilibrium (d : ℕ) (hd : 3≤d) (K : Set (E d)) (hK : IsCompact K)
    (hcap : capacity d K≠0) : EquilibriumData d K := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : Nonempty K := (nonempty_of_newtonianCapacityOn_ne_zero d K hcap).to_subtype
  refine ⟨rieszEquilibrium (α := K) (d-2), ?_, ?_⟩
  · change weightedRieszEnergy (newtonianCoefficient d) (d-2)
      (rieszEquilibrium (α := K) (d-2) : Measure K) =
      (weightedRieszCapacity (α := K) (newtonianCoefficient d) (d-2))⁻¹
    rw [weightedEquilibrium_energy]
    simp only [weightedRieszCapacity, inv_inv]
  · intro ν
    exact weightedEquilibrium_minimal (newtonianCoefficient d) (d-2) ν

theorem equilibrium_pushforward_eq_canonical (d : ℕ) (hd : 3≤d)
    (K : Set (E d)) (hK : IsCompact K) (hcap : capacity d K≠0) :
    (equilibrium d hd K hK hcap).val.map (fun x : K => (x : E d)) =
      canonicalEquilibriumProbability d hd K hK hcap := by
  let σ : ProbabilityMeasure K := (equilibrium d hd K hK hcap).val
  apply supported_minimizing_probability_eq_canonical d hd K hK hcap
  · change (Measure.map (Subtype.val : K → E d) (σ : Measure K)) Kᶜ = 0
    rw [Measure.map_apply continuous_subtype_val.measurable hK.isClosed.measurableSet.compl]
    simp
  · change weightedRieszEnergy (newtonianCoefficient d) (d-2)
      (Measure.map (Subtype.val : K → E d) (σ : Measure K)) =
      (newtonianCapacityOn d K)⁻¹
    have hiso : Isometry (Subtype.val : K → E d) := fun _ _ => rfl
    rw [weightedRieszEnergy_map_isometry _ _ _ hiso]
    exact (equilibrium d hd K hK hcap).property.1

end PalomarHarmonic
