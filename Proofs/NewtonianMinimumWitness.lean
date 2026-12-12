module

public import NewtonianCanonicalProbability

@[expose] public section


/-! Identification of a genuine supported finite measure from its actual
mass and an actual energy upper bound. Minimum energy and uniqueness are
proved earlier; no minimizing-property field is supplied here. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace HarmonicMeasure.Potential

theorem measure_eq_scaled_canonical_of_energy_le
    (d : ℕ) (hd : 3 ≤ d) (K : Set (Euclidean d)) (hK : IsCompact K)
    (hcap : newtonianCapacityOn d K ≠ 0)
    (ν : Measure (Euclidean d)) [IsFiniteMeasure ν]
    (hs : ν Kᶜ = 0) (C : ℝ≥0∞) (hC0 : C ≠ 0) (hCtop : C ≠ ⊤)
    (hmass : ν univ = C * newtonianCapacityOn d K)
    (hI : newtonianEnergy d ν ≤ C * ν univ) :
    ν = C • canonicalCapacitaryMeasure d hd K hK := by
  have hm0 : ν univ ≠ 0 := by rw [hmass]; exact mul_ne_zero hC0 hcap
  have hmtop : ν univ ≠ ⊤ := measure_ne_top _ _
  let π : ProbabilityMeasure (Euclidean d) := ⟨(ν univ)⁻¹ • ν, ⟨by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hm0 hmtop⟩⟩
  have hπs : (π : Measure (Euclidean d)) Kᶜ = 0 := by
    change ((ν univ)⁻¹ • ν) Kᶜ = 0
    rw [Measure.smul_apply, hs, smul_eq_mul, mul_zero]
  have hπI : newtonianEnergy d (π : Measure (Euclidean d)) = (newtonianCapacityOn d K)⁻¹ := by
    apply le_antisymm
    · change newtonianEnergy d ((ν univ)⁻¹ • ν) ≤ _
      rw [newtonianEnergy_smul]
      calc
        _ ≤ ((ν univ)⁻¹)^2 * (C * ν univ) := mul_le_mul' le_rfl hI
        _ = C * ((ν univ)⁻¹ * ν univ) * (ν univ)⁻¹ := by ring
        _ = C * (ν univ)⁻¹ := by rw [ENNReal.inv_mul_cancel hm0 hmtop, mul_one]
        _ = _ := by
          rw [hmass, ENNReal.mul_inv (Or.inl hC0) (Or.inl hCtop), ←mul_assoc,
            ENNReal.mul_inv_cancel hC0 hCtop, one_mul]
    · exact newtonianMinimum_le_energy_of_supported d K hK.measurableSet π hπs
  have he := canonicalCapacitaryMeasure_eq_smul_minimizing_probability d hd K hK hcap π hπs hπI
  have hre : ν univ • (π : Measure (Euclidean d)) = ν := by
    change ν univ • ((ν univ)⁻¹ • ν) = ν
    rw [smul_smul, ENNReal.mul_inv_cancel hm0 hmtop, one_smul]
  calc
    ν = ν univ • (π : Measure (Euclidean d)) := hre.symm
    _ = (C * newtonianCapacityOn d K) • (π : Measure (Euclidean d)) := by rw [hmass]
    _ = C • (newtonianCapacityOn d K • (π : Measure (Euclidean d))) := (smul_smul _ _ _).symm
    _ = C • canonicalCapacitaryMeasure d hd K hK := by rw [←he]


end HarmonicMeasure.Potential
