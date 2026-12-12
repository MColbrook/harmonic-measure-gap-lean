module

public import NewtonianTraceInequality
public import DirichletEquilibriumEnergy

@[expose] public section


/-! Equality of the actual normalized probability-energy capacity and the
actual smooth thin-obstacle variational capacity for compact sets.
The first direction uses the proved trace inequality on every genuine
smooth competitor. The other normalizes the actually constructed source
whose actual Newtonian energy equals its mass and the variational capacity.
Neither direction assumes a capacity comparison or a contact theorem. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open HarmonicMeasure.Reduction
open scoped Topology ContDiff ENNReal

namespace HarmonicMeasure.Potential
open BMCompactCapacityV2

theorem inv_newtonianEnergy_le_variationalCapacity_of_supported_probability
    (d : ℕ) (hd : 3 ≤ d) (K : Set (Euclidean d)) (_hK : MeasurableSet K)
    (ν : ProbabilityMeasure (Euclidean d)) (hs : (ν : Measure (Euclidean d)) Kᶜ = 0) :
    (newtonianEnergy d (ν : Measure (Euclidean d)))⁻¹ ≤ variationalCapacity 2 K := by
  by_cases hI : newtonianEnergy d (ν : Measure (Euclidean d)) = ⊤
  · simp only [hI, ENNReal.inv_top, zero_le]
  unfold variationalCapacity relativeCapacity
  apply le_iInf
  intro φ
  apply le_iInf
  intro hφ
  have hi : Integrable φ (ν : Measure (Euclidean d)) :=
    hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1
  have hae : ∀ᵐ x ∂(ν : Measure (Euclidean d)), x ∈ K := ae_iff.mpr hs
  have hone : (1 : ℝ) ≤ ∫ x, φ x ∂(ν : Measure (Euclidean d)) := by
    have h := integral_mono_ae (integrable_const (1 : ℝ)) hi
      (hae.mono (fun x hx => hφ.2.2.2 x hx))
    simpa using h
  have hsq : (1 : ℝ) ≤ (∫ x, φ x ∂(ν : Measure (Euclidean d))) ^ 2 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hone 2
  have htrace := integral_test_sq_le_newtonianEnergy_mul_dirichlet
    d hd (ν : Measure (Euclidean d)) hI hφ.1 hφ.2.1
  have hprod : (1 : ℝ≥0∞) ≤ newtonianEnergy d (ν : Measure (Euclidean d)) * pEnergy 2 univ φ := by
    calc
      (1 : ℝ≥0∞) = ENNReal.ofReal (1 : ℝ) := by norm_num
      _ ≤ ENNReal.ofReal ((newtonianEnergy d (ν : Measure (Euclidean d))).toReal *
          (∫ x, ‖gradient φ x‖ ^ 2)) := ENNReal.ofReal_le_ofReal (hsq.trans htrace)
      _ = _ := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hI,
          pEnergy_univ_eq_ofReal_integral 2 (by norm_num) hφ.1 hφ.2.1]
        simp only [Real.rpow_two]
  exact (ENNReal.inv_le_iff_le_mul
    (fun h => False.elim ((pEnergy_ne_top_of_smooth_compactSupport 2 (by norm_num)
      univ hφ.1 hφ.2.1) h)) (fun h => False.elim (hI h))).mpr hprod

theorem newtonianCapacityOn_le_variationalCapacity (d : ℕ) (hd : 3 ≤ d)
    (K : Set (Euclidean d)) (hK : MeasurableSet K) :
    newtonianCapacityOn d K ≤ variationalCapacity 2 K := by
  unfold newtonianCapacityOn weightedRieszCapacity minimumWeightedRieszEnergy
  rw [ENNReal.inv_iInf]
  apply iSup_le
  intro σ
  let ν : ProbabilityMeasure (Euclidean d) := σ.map Subtype.val
  have hs : (ν : Measure (Euclidean d)) Kᶜ = 0 := by
    change (Measure.map (Subtype.val : K → Euclidean d) (σ : Measure K)) Kᶜ = 0
    rw [Measure.map_apply continuous_subtype_val.measurable hK.compl]
    simp
  have he : newtonianEnergy d (ν : Measure (Euclidean d)) =
      weightedRieszEnergy (newtonianCoefficient d) (d - 2) (σ : Measure K) := by
    change weightedRieszEnergy (newtonianCoefficient d) (d - 2)
      (Measure.map (Subtype.val : K → Euclidean d) (σ : Measure K)) = _
    exact weightedRieszEnergy_map_isometry (newtonianCoefficient d) (d - 2)
      (Subtype.val : K → Euclidean d) (fun _ _ => rfl) (σ : Measure K)
  simpa only [he] using
    inv_newtonianEnergy_le_variationalCapacity_of_supported_probability d hd K hK ν hs

theorem mass_le_newtonianCapacityOn_of_energy_eq_mass
    (d : ℕ) (K : Set (Euclidean d)) (hK : MeasurableSet K)
    (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    (hs : μ Kᶜ = 0) (hI : newtonianEnergy d μ = μ univ) :
    μ univ ≤ newtonianCapacityOn d K := by
  by_cases h0 : μ univ = 0
  · simp only [h0, zero_le]
  let ρ : Measure (Euclidean d) := (μ univ)⁻¹ • μ
  let ν : ProbabilityMeasure (Euclidean d) := ⟨ρ, ⟨by
    change ((μ univ)⁻¹ • μ) univ = 1
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel h0 (measure_ne_top μ univ)⟩⟩
  have hνs : (ν : Measure (Euclidean d)) Kᶜ = 0 := by
    change ((μ univ)⁻¹ • μ) Kᶜ = 0
    simp only [Measure.smul_apply, hs, smul_eq_mul, mul_zero]
  have hνI : newtonianEnergy d (ν : Measure (Euclidean d)) = (μ univ)⁻¹ := by
    change newtonianEnergy d ((μ univ)⁻¹ • μ) = _
    rw [newtonianEnergy_smul, hI, pow_two, mul_assoc,
      ENNReal.inv_mul_cancel h0 (measure_ne_top μ univ), mul_one]
  have hmin := newtonianMinimum_le_energy_of_supported d K hK ν hνs
  rw [hνI] at hmin
  simpa only [inv_inv] using ENNReal.inv_le_inv.mpr hmin

theorem newtonianCapacityOn_eq_variationalCapacity_of_isCompact
    (d : ℕ) (hd : 3 ≤ d) (K : Set (Euclidean d)) (hK : IsCompact K) :
    newtonianCapacityOn d K = variationalCapacity 2 K := by
  apply le_antisymm (newtonianCapacityOn_le_variationalCapacity d hd K hK.measurableSet)
  obtain ⟨g, μ, hfinite, _hregular, hs, _hmassEnergy, hmassCap, _hU,
    hI, _hcontact, _hIfinite, _hUlp, _hg, _hgi, _hloc, _hw, _hsource, _happrox⟩ :=
      exists_dirichlet_equilibrium_source_energy_identity d hd hK
  let _ := hfinite
  rw [←hmassCap]
  exact mass_le_newtonianCapacityOn_of_energy_eq_mass d K hK.measurableSet μ hs hI


end HarmonicMeasure.Potential
