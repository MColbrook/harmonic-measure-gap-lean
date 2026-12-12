module

public import SmoothMeasureExt
public import NewtonianCapacitarySource

@[expose] public section


/-! Genuine uniqueness of compact nonpolar equilibrium probabilities.
Equality of actual finite-energy heat elements implies equality of every
smooth compact measure pairing, hence actual measure equality. The minimum
uniqueness proof uses the proved first variation and the literal Hilbert
norm identity; no uniqueness or strict-definiteness field is assumed. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff ENNReal

namespace HarmonicMeasure.Potential

theorem measure_eq_of_heatDensityLp_eq (d : ℕ) (hd : 3 ≤ d)
    (μ ν : Measure (Euclidean d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [μ.Regular] [ν.Regular]
    (hIμ : newtonianEnergy d μ ≠ ⊤) (hIν : newtonianEnergy d ν ≠ ⊤)
    (he : (newtonianHeatDensity_memLp_two d hd μ hIμ).toLp (newtonianHeatDensity d μ) =
      (newtonianHeatDensity_memLp_two d hd ν hIν).toLp (newtonianHeatDensity d ν)) : μ = ν := by
  apply measure_eq_of_integral_smooth_compact_eq d μ ν
  intro φ hφ hc
  obtain ⟨T, _hNorm, hPair⟩ := exists_testCharge_heatElement d hd hφ hc
  rw [hPair μ hIμ, hPair ν hIν, he]

theorem supported_probability_minimum_unique
    (d : ℕ) (hd : 3 ≤ d) (K : Set (Euclidean d))
    (μ ν : ProbabilityMeasure (Euclidean d))
    [(μ : Measure (Euclidean d)).Regular] [(ν : Measure (Euclidean d)).Regular]
    (hμs : (μ : Measure (Euclidean d)) Kᶜ = 0)
    (hνs : (ν : Measure (Euclidean d)) Kᶜ = 0)
    (hIμ : newtonianEnergy d (μ : Measure (Euclidean d)) ≠ ⊤)
    (hIν : newtonianEnergy d (ν : Measure (Euclidean d)) ≠ ⊤)
    (hIeq : newtonianEnergy d (μ : Measure (Euclidean d)) = newtonianEnergy d (ν : Measure (Euclidean d)))
    (hmin : ∀ ρ : ProbabilityMeasure (Euclidean d),
      (ρ : Measure (Euclidean d)) Kᶜ = 0 →
        newtonianEnergy d (μ : Measure (Euclidean d)) ≤ newtonianEnergy d (ρ : Measure (Euclidean d))) :
    μ = ν := by
  let A := (newtonianHeatDensity_memLp_two d hd (μ : Measure (Euclidean d)) hIμ).toLp
    (newtonianHeatDensity d (μ : Measure (Euclidean d)))
  let B := (newtonianHeatDensity_memLp_two d hd (ν : Measure (Euclidean d)) hIν).toLp
    (newtonianHeatDensity d (ν : Measure (Euclidean d)))
  have hA : ‖A‖ ^ 2 = (newtonianEnergy d (μ : Measure (Euclidean d))).toReal :=
    (newtonianEnergy_toReal_eq_norm_heatDensity_sq d hd (μ : Measure (Euclidean d)) hIμ).symm
  have hB : ‖B‖ ^ 2 = (newtonianEnergy d (μ : Measure (Euclidean d))).toReal := by
    rw [hIeq]
    exact (newtonianEnergy_toReal_eq_norm_heatDensity_sq d hd (ν : Measure (Euclidean d)) hIν).symm
  have hge : (newtonianEnergy d (μ : Measure (Euclidean d))).toReal ≤ inner ℝ A B := by
    have h := newtonianMixedEnergy_ge_minimum_firstVariation d hd K μ ν hμs hνs hIμ hIν hmin
    rw [newtonianMixedEnergy_toReal_eq_inner_heatDensity d hd
      (μ : Measure (Euclidean d)) (ν : Measure (Euclidean d)) hIμ hIν] at h
    exact h
  have hn : ‖A - B‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, hA, hB]
    linarith
  have hn0 : ‖A - B‖ = 0 := by nlinarith [norm_nonneg (A - B)]
  have he : A = B := sub_eq_zero.mp (norm_eq_zero.mp hn0)
  apply Subtype.ext
  exact measure_eq_of_heatDensityLp_eq d hd
    (μ : Measure (Euclidean d)) (ν : Measure (Euclidean d)) hIμ hIν he

theorem existsUnique_newtonian_equilibrium_probability
    (d : ℕ) (hd : 3 ≤ d) (K : Set (Euclidean d)) (hK : IsCompact K)
    (hcap : newtonianCapacityOn d K ≠ 0) :
    ∃! μ : ProbabilityMeasure (Euclidean d),
      (μ : Measure (Euclidean d)) Kᶜ = 0 ∧
        newtonianEnergy d (μ : Measure (Euclidean d)) = (newtonianCapacityOn d K)⁻¹ := by
  obtain ⟨μ, hμs, hμI⟩ := exists_ambient_newtonian_equilibrium d K hK
    (nonempty_of_newtonianCapacityOn_ne_zero d K hcap)
  have hIμ : newtonianEnergy d (μ : Measure (Euclidean d)) ≠ ⊤ := by
    rw [hμI]
    exact ENNReal.inv_ne_top.mpr hcap
  refine ⟨μ, ⟨hμs, hμI⟩, ?_⟩
  intro ν hν
  have hIν : newtonianEnergy d (ν : Measure (Euclidean d)) ≠ ⊤ := by
    rw [hν.2]
    exact ENNReal.inv_ne_top.mpr hcap
  have hmin (ρ : ProbabilityMeasure (Euclidean d)) (hρs : (ρ : Measure (Euclidean d)) Kᶜ = 0) :
      newtonianEnergy d (μ : Measure (Euclidean d)) ≤ newtonianEnergy d (ρ : Measure (Euclidean d)) := by
    rw [hμI]
    exact newtonianMinimum_le_energy_of_supported d K hK.measurableSet ρ hρs
  exact (supported_probability_minimum_unique d hd K μ ν hμs hν.1 hIμ hIν
    (hμI.trans hν.2.symm) hmin).symm

theorem newtonian_capacitary_source_unique
    (d : ℕ) (hd : 3 ≤ d) (K : Set (Euclidean d)) (hK : MeasurableSet K)
    (μ ν : Measure (Euclidean d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [μ.Regular] [ν.Regular]
    (hμs : μ Kᶜ = 0) (hνs : ν Kᶜ = 0)
    (hμI : newtonianEnergy d μ = μ univ) (hνI : newtonianEnergy d ν = ν univ)
    (hμcap : μ univ = newtonianCapacityOn d K) (hνcap : ν univ = newtonianCapacityOn d K) :
    μ = ν := by
  have hmass : ν univ = μ univ := hνcap.trans hμcap.symm
  by_cases h0 : μ univ = 0
  · have hμ0 : μ = 0 := Measure.measure_univ_eq_zero.mp h0
    have hν0 : ν = 0 := Measure.measure_univ_eq_zero.mp (hmass.trans h0)
    exact hμ0.trans hν0.symm
  let π : ProbabilityMeasure (Euclidean d) := ⟨(μ univ)⁻¹ • μ, ⟨by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel h0 (measure_ne_top μ univ)⟩⟩
  let σ : ProbabilityMeasure (Euclidean d) := ⟨(μ univ)⁻¹ • ν, ⟨by
    rw [Measure.smul_apply, smul_eq_mul, hmass]
    exact ENNReal.inv_mul_cancel h0 (measure_ne_top μ univ)⟩⟩
  have hπs : (π : Measure (Euclidean d)) Kᶜ = 0 := by
    change ((μ univ)⁻¹ • μ) Kᶜ = 0
    simp only [Measure.smul_apply, hμs, smul_eq_mul, mul_zero]
  have hσs : (σ : Measure (Euclidean d)) Kᶜ = 0 := by
    change ((μ univ)⁻¹ • ν) Kᶜ = 0
    simp only [Measure.smul_apply, hνs, smul_eq_mul, mul_zero]
  have hπI : newtonianEnergy d (π : Measure (Euclidean d)) = (μ univ)⁻¹ := by
    change newtonianEnergy d ((μ univ)⁻¹ • μ) = _
    rw [newtonianEnergy_smul, hμI, pow_two, mul_assoc,
      ENNReal.inv_mul_cancel h0 (measure_ne_top μ univ), mul_one]
  have hσI : newtonianEnergy d (σ : Measure (Euclidean d)) = (μ univ)⁻¹ := by
    change newtonianEnergy d ((μ univ)⁻¹ • ν) = _
    rw [newtonianEnergy_smul, hνI, hmass, pow_two, mul_assoc,
      ENNReal.inv_mul_cancel h0 (measure_ne_top μ univ), mul_one]
  have hπfin : newtonianEnergy d (π : Measure (Euclidean d)) ≠ ⊤ := by
    rw [hπI]
    exact ENNReal.inv_ne_top.mpr h0
  have hσfin : newtonianEnergy d (σ : Measure (Euclidean d)) ≠ ⊤ := by
    rw [hσI]
    exact ENNReal.inv_ne_top.mpr h0
  have hmin (ρ : ProbabilityMeasure (Euclidean d)) (hρs : (ρ : Measure (Euclidean d)) Kᶜ = 0) :
      newtonianEnergy d (π : Measure (Euclidean d)) ≤ newtonianEnergy d (ρ : Measure (Euclidean d)) := by
    rw [hπI, hμcap]
    exact newtonianMinimum_le_energy_of_supported d K hK ρ hρs
  have he : π = σ := supported_probability_minimum_unique d hd K π σ hπs hσs
    hπfin hσfin (hπI.trans hσI.symm) hmin
  have hreMu : μ univ • (π : Measure (Euclidean d)) = μ := by
    change μ univ • ((μ univ)⁻¹ • μ) = μ
    rw [smul_smul, ENNReal.mul_inv_cancel h0 (measure_ne_top μ univ), one_smul]
  have hreν : μ univ • (σ : Measure (Euclidean d)) = ν := by
    change μ univ • ((μ univ)⁻¹ • ν) = ν
    rw [smul_smul, ENNReal.mul_inv_cancel h0 (measure_ne_top μ univ), one_smul]
  exact hreMu.symm.trans ((congrArg (fun ρ : ProbabilityMeasure (Euclidean d) =>
    μ univ • (ρ : Measure (Euclidean d))) he).trans hreν)


end HarmonicMeasure.Potential
