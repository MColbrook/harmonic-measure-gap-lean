module

public import CapacitaryDimensionBound
public import NewtonianCanonicalProbability

@[expose] public section


/-! The compact bound for the actual canonical equilibrium probability and
for every actual compact-carried minimizing probability. Normalization is
proved to preserve the genuine Borel-full-carrier Hausdorff dimension. -/
noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped ENNReal
namespace HarmonicMeasure.Heat

theorem canonical_equilibrium_upperHausdorffDim_le (d : ℕ) (hd : 3≤d)
    (K : Set (Ambient d)) (hK : IsCompact K) (hcap : newtonianCapacityOn d K≠0) :
    upperHausdorffDim (canonicalEquilibriumProbability d hd K hK hcap : Measure (Ambient d))≤
      ENNReal.ofReal ((d : ℝ)-2/3) := by
  rw [canonicalEquilibriumProbability_coe]
  rw [upperHausdorffDim_smul (ENNReal.inv_ne_zero.mpr
    (newtonianCapacityOn_ne_top d K hK (nonempty_of_newtonianCapacityOn_ne_zero d K hcap)))]
  exact canonical_capacitary_upperHausdorffDim_le d hd K hK (pos_iff_ne_zero.mpr hcap)

theorem minimizing_probability_upperHausdorffDim_le (d : ℕ) (hd : 3≤d)
    (K : Set (Ambient d)) (hK : IsCompact K) (hcap : newtonianCapacityOn d K≠0)
    (π : ProbabilityMeasure (Ambient d)) (hπK : (π : Measure (Ambient d)) Kᶜ=0)
    (hπI : newtonianEnergy d (π : Measure (Ambient d))=(newtonianCapacityOn d K)⁻¹) :
    upperHausdorffDim (π : Measure (Ambient d))≤ENNReal.ofReal ((d : ℝ)-2/3) := by
  have hBound := canonical_capacitary_upperHausdorffDim_le d hd K hK (pos_iff_ne_zero.mpr hcap)
  rw [canonicalCapacitaryMeasure_eq_smul_minimizing_probability d hd K hK hcap π hπK hπI,
    upperHausdorffDim_smul hcap] at hBound
  exact hBound

end HarmonicMeasure.Heat
