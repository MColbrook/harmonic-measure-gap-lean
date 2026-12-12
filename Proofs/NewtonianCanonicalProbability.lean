module

public import NewtonianCanonical

@[expose] public section


/-! The literal canonical equilibrium probability is the actual canonical
capacitary charge divided by its nonzero actual capacity. Its probability,
support, energy and minimum properties are proved from the constructed
source data. This fixes a concrete paper probability without assuming an
equilibrium-property record. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace HarmonicMeasure.Potential

def canonicalEquilibriumProbability (d : ℕ) (hd : 3 ≤ d)
    (K : Set (Euclidean d)) (hK : IsCompact K) (hcap : newtonianCapacityOn d K ≠ 0) :
    ProbabilityMeasure (Euclidean d) :=
  ⟨(newtonianCapacityOn d K)⁻¹ • canonicalCapacitaryMeasure d hd K hK, by
    obtain ⟨g, hfinite, _hregular, _hs, _hmassEnergy, hmass, _hdata⟩ :=
      canonicalCapacitaryMeasure_source_data d hd K hK
    let _ : IsFiniteMeasure (canonicalCapacitaryMeasure d hd K hK) := hfinite
    refine ⟨?_⟩
    rw [Measure.smul_apply, smul_eq_mul, hmass]
    exact ENNReal.inv_mul_cancel hcap (by rw [←hmass]; exact measure_ne_top _ _)⟩

theorem canonicalEquilibriumProbability_coe (d : ℕ) (hd : 3 ≤ d)
    (K : Set (Euclidean d)) (hK : IsCompact K) (hcap : newtonianCapacityOn d K ≠ 0) :
    (canonicalEquilibriumProbability d hd K hK hcap : Measure (Euclidean d)) =
      (newtonianCapacityOn d K)⁻¹ • canonicalCapacitaryMeasure d hd K hK := rfl

theorem canonicalEquilibriumProbability_carried (d : ℕ) (hd : 3 ≤ d)
    (K : Set (Euclidean d)) (hK : IsCompact K) (hcap : newtonianCapacityOn d K ≠ 0) :
    (canonicalEquilibriumProbability d hd K hK hcap : Measure (Euclidean d)) Kᶜ = 0 := by
  obtain ⟨g, _hfinite, _hregular, hs, _hdata⟩ := canonicalCapacitaryMeasure_source_data d hd K hK
  rw [canonicalEquilibriumProbability_coe, Measure.smul_apply, hs, smul_eq_mul, mul_zero]

theorem canonicalEquilibriumProbability_energy (d : ℕ) (hd : 3 ≤ d)
    (K : Set (Euclidean d)) (hK : IsCompact K) (hcap : newtonianCapacityOn d K ≠ 0) :
    newtonianEnergy d (canonicalEquilibriumProbability d hd K hK hcap : Measure (Euclidean d)) =
      (newtonianCapacityOn d K)⁻¹ := by
  obtain ⟨g, hfinite, _hregular, _hs, _hmassEnergy, hmass, _hmassVar, _hU, hI, _hdata⟩ :=
    canonicalCapacitaryMeasure_source_data d hd K hK
  let _ : IsFiniteMeasure (canonicalCapacitaryMeasure d hd K hK) := hfinite
  have hCfin : newtonianCapacityOn d K ≠ ⊤ := by rw [←hmass]; exact measure_ne_top _ _
  rw [canonicalEquilibriumProbability_coe, newtonianEnergy_smul, hI, hmass, pow_two,
    mul_assoc, ENNReal.inv_mul_cancel hcap hCfin, mul_one]

theorem canonicalCapacitaryMeasure_eq_capacity_smul_probability (d : ℕ) (hd : 3 ≤ d)
    (K : Set (Euclidean d)) (hK : IsCompact K) (hcap : newtonianCapacityOn d K ≠ 0) :
    canonicalCapacitaryMeasure d hd K hK = newtonianCapacityOn d K •
      (canonicalEquilibriumProbability d hd K hK hcap : Measure (Euclidean d)) := by
  obtain ⟨g, hfinite, _hregular, _hs, _hmassEnergy, hmass, _hdata⟩ :=
    canonicalCapacitaryMeasure_source_data d hd K hK
  let _ : IsFiniteMeasure (canonicalCapacitaryMeasure d hd K hK) := hfinite
  have hCfin : newtonianCapacityOn d K ≠ ⊤ := by rw [←hmass]; exact measure_ne_top _ _
  rw [canonicalEquilibriumProbability_coe, smul_smul, ENNReal.mul_inv_cancel hcap hCfin, one_smul]

theorem canonicalEquilibriumProbability_minimal (d : ℕ) (hd : 3 ≤ d)
    (K : Set (Euclidean d)) (hK : IsCompact K) (hcap : newtonianCapacityOn d K ≠ 0)
    (ν : ProbabilityMeasure (Euclidean d)) (hs : (ν : Measure (Euclidean d)) Kᶜ = 0) :
    newtonianEnergy d (canonicalEquilibriumProbability d hd K hK hcap : Measure (Euclidean d)) ≤
      newtonianEnergy d (ν : Measure (Euclidean d)) := by
  rw [canonicalEquilibriumProbability_energy]
  exact newtonianMinimum_le_energy_of_supported d K hK.measurableSet ν hs


end HarmonicMeasure.Potential
