module

public import HarmonicMeasure.NewtonianRieszLimit
public import HarmonicMeasure.MovingCompactCapacity
public import HarmonicMeasure.UniformEnergyBudget

@[expose] public section


/-! A genuine uniform Riesz-energy budget for the actual canonical equilibrium
probabilities of compact approximants whose capacities converge positively.
This avoids any unproved auxiliary charge bound in the matching application. -/
noncomputable section
open Filter Set Function MeasureTheory
open HarmonicMeasure.Approximation
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Potential

theorem canonicalEquilibriumProbability_rieszEnergy (d : ℕ) (hd : 3 ≤ d)
    (K : Set (Euclidean d)) (hK : IsCompact K) (hcap : newtonianCapacityOn d K≠0) :
    rieszEnergy (d-2) (canonicalEquilibriumProbability d hd K hK hcap : Measure (Euclidean d))=
      (newtonianCoefficient d)⁻¹*(newtonianCapacityOn d K)⁻¹ := by
  let r := rieszEnergy (d-2) (canonicalEquilibriumProbability d hd K hK hcap : Measure (Euclidean d))
  have hEnergy : newtonianCoefficient d*r=(newtonianCapacityOn d K)⁻¹ := by
    simpa only [r,newtonianEnergy,weightedRieszEnergy_eq] using
      canonicalEquilibriumProbability_energy d hd K hK hcap
  calc
    _ = (newtonianCoefficient d)⁻¹*(newtonianCoefficient d*r) := by
      rw [←mul_assoc,ENNReal.inv_mul_cancel (newtonianCoefficient_pos d).ne'
        (newtonianCoefficient_ne_top d hd),one_mul]
    _ = _ := by rw [hEnergy]

theorem exists_uniform_canonical_riesz_energy_budget (d : ℕ) (hd : 3 ≤ d)
    (E : Set (Euclidean d)) (hcapE : newtonianCapacityOn d E≠0)
    (K : ℕ → Set (Euclidean d)) (hK : ∀ j,IsCompact (K j))
    (hcapK : ∀ j,newtonianCapacityOn d (K j)≠0)
    (hCap : Tendsto (fun j => newtonianCapacityOn d (K j)) atTop (𝓝 (newtonianCapacityOn d E))) :
    ∃ B : NNReal,0 < B ∧ ∀ᶠ j in atTop,
      rieszEnergy (d-2) (canonicalEquilibriumProbability d hd (K j) (hK j) (hcapK j) :
        Measure (Euclidean d)) ≤ (B : ENNReal) := by
  have hInv : Tendsto (fun j => (newtonianCapacityOn d (K j))⁻¹) atTop
      (𝓝 ((newtonianCapacityOn d E)⁻¹)) := tendsto_inv_iff.2 hCap
  have hEnergy := ENNReal.Tendsto.const_mul hInv
    (Or.inr (ENNReal.inv_ne_top.mpr (newtonianCoefficient_pos d).ne'))
  have hFinite : (newtonianCoefficient d)⁻¹*(newtonianCapacityOn d E)⁻¹≠⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (newtonianCoefficient_pos d).ne')
      (ENNReal.inv_ne_top.mpr hcapE)
  apply exists_uniform_finite_energy_budget _ _ hFinite
  simpa only [canonicalEquilibriumProbability_rieszEnergy] using hEnergy.limsup_eq.le

end HarmonicMeasure.Potential
