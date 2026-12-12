module

public import NewtonianFirstVariation

@[expose] public section


/-! Genuine lower Frostman contact from actual minimizing probabilities.
The exceptional set is proved to have zero actual normalized Newtonian
probability-energy capacity. No contact or exceptional-set property is
postulated as part of a measure's definition. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ENNReal

namespace HarmonicMeasure.Potential

theorem exists_supported_finiteEnergy_probability_of_capacity_ne_zero
    (d : ℕ) (B : Set (Euclidean d)) (hB : MeasurableSet B)
    (hcap : newtonianCapacityOn d B ≠ 0) :
    ∃ ν : ProbabilityMeasure (Euclidean d),
      (ν : Measure (Euclidean d)) Bᶜ = 0 ∧ newtonianEnergy d (ν : Measure (Euclidean d)) ≠ ⊤ := by
  have hmin : minimumWeightedRieszEnergy (α := B) (newtonianCoefficient d) (d - 2) ≠ ⊤ :=
    ENNReal.inv_ne_zero.mp hcap
  obtain ⟨σ, hσ⟩ := iInf_lt_top.mp (lt_top_iff_ne_top.mpr hmin)
  let ν : ProbabilityMeasure (Euclidean d) := σ.map Subtype.val
  refine ⟨ν, ?_, ?_⟩
  · change (Measure.map (Subtype.val : B → Euclidean d) (σ : Measure B)) Bᶜ = 0
    rw [Measure.map_apply continuous_subtype_val.measurable hB.compl]
    simp
  · change weightedRieszEnergy (newtonianCoefficient d) (d - 2)
      (Measure.map (Subtype.val : B → Euclidean d) (σ : Measure B)) ≠ ⊤
    rw [weightedRieszEnergy_map_isometry (newtonianCoefficient d) (d - 2)
      (Subtype.val : B → Euclidean d) (fun _ _ => rfl) (σ : Measure B)]
    exact ne_of_lt hσ

theorem probability_minimum_lower_contact_polar
    (d : ℕ) (hd : 3 ≤ d) (K : Set (Euclidean d)) (hK : MeasurableSet K)
    (μ : ProbabilityMeasure (Euclidean d))
    (hμs : (μ : Measure (Euclidean d)) Kᶜ = 0)
    (hIμ : newtonianEnergy d (μ : Measure (Euclidean d)) ≠ ⊤)
    (hmin : ∀ ρ : ProbabilityMeasure (Euclidean d),
      (ρ : Measure (Euclidean d)) Kᶜ = 0 →
        newtonianEnergy d (μ : Measure (Euclidean d)) ≤ newtonianEnergy d (ρ : Measure (Euclidean d))) :
    newtonianCapacityOn d {x | x ∈ K ∧ newtonianPotential d (μ : Measure (Euclidean d)) x <
      newtonianEnergy d (μ : Measure (Euclidean d))} = 0 := by
  let B : Set (Euclidean d) := {x | x ∈ K ∧ newtonianPotential d (μ : Measure (Euclidean d)) x <
    newtonianEnergy d (μ : Measure (Euclidean d))}
  have hB : MeasurableSet B := hK.inter (measurableSet_lt
    (HarmonicMeasure.Heat.newtonianPotential_measurable d (μ : Measure (Euclidean d))) measurable_const)
  by_contra hcap
  obtain ⟨ν, hνB, hIν⟩ := exists_supported_finiteEnergy_probability_of_capacity_ne_zero d B hB hcap
  have hνs : (ν : Measure (Euclidean d)) Kᶜ = 0 := by
    apply le_antisymm _ bot_le
    calc
      (ν : Measure (Euclidean d)) Kᶜ ≤ (ν : Measure (Euclidean d)) Bᶜ :=
        measure_mono (compl_subset_compl.mpr (fun _ hx => hx.1))
      _ = 0 := hνB
  have hνae : ∀ᵐ x ∂(ν : Measure (Euclidean d)), x ∈ B := ae_iff.mpr hνB
  have hM := newtonianMixedEnergy_ne_top_of_finite_energy d hd
    (ν : Measure (Euclidean d)) (μ : Measure (Euclidean d)) hIν hIμ
  have hge : newtonianEnergy d (μ : Measure (Euclidean d)) ≤
      newtonianMixedEnergy d (ν : Measure (Euclidean d)) (μ : Measure (Euclidean d)) := by
    apply (ENNReal.toReal_le_toReal hIμ hM).mp
    rw [newtonianMixedEnergy_symm d (ν : Measure (Euclidean d)) (μ : Measure (Euclidean d))]
    exact newtonianMixedEnergy_ge_minimum_firstVariation d hd K μ ν hμs hνs hIμ hIν hmin
  have hle : (fun x => newtonianPotential d (μ : Measure (Euclidean d)) x) ≤ᵐ[(ν : Measure (Euclidean d))]
      (fun _x => newtonianEnergy d (μ : Measure (Euclidean d))) :=
    hνae.mono (fun _ hx => hx.2.le)
  have heq : (fun x => newtonianPotential d (μ : Measure (Euclidean d)) x) =ᵐ[(ν : Measure (Euclidean d))]
      (fun _x => newtonianEnergy d (μ : Measure (Euclidean d))) := by
    apply ae_eq_of_ae_le_of_lintegral_le hle hM aemeasurable_const
    simpa only [lintegral_const, measure_univ, mul_one, newtonianMixedEnergy] using hge
  have hfalse : ∀ᵐ x ∂(ν : Measure (Euclidean d)), False := by
    filter_upwards [hνae, heq] with x hx he
    exact (ne_of_lt hx.2) he
  have hz : (ν : Measure (Euclidean d)) univ = 0 := by simpa only [ae_iff, not_false_eq_true, ofPred_true] using hfalse
  have : (1 : ℝ≥0∞) = 0 := by simpa only [measure_univ] using hz
  exact one_ne_zero this

theorem newtonianPotential_smul (d : ℕ) (a : ℝ≥0∞)
    (μ : Measure (Euclidean d)) (x : Euclidean d) :
    newtonianPotential d (a • μ) x = a * newtonianPotential d μ x :=
  lintegral_smul_measure _ _

theorem capacitary_source_lower_contact_polar
    (d : ℕ) (hd : 3 ≤ d) (K : Set (Euclidean d)) (hK : MeasurableSet K)
    (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    (hs : μ Kᶜ = 0) (hI : newtonianEnergy d μ = μ univ)
    (hcap : μ univ = newtonianCapacityOn d K) :
    newtonianCapacityOn d {x | x ∈ K ∧ newtonianPotential d μ x < 1} = 0 := by
  by_cases h0 : μ univ = 0
  · apply le_antisymm _ bot_le
    calc
      newtonianCapacityOn d {x | x ∈ K ∧ newtonianPotential d μ x < 1} ≤ newtonianCapacityOn d K :=
        newtonianCapacityOn_mono d (fun _ hx => hx.1)
      _ = 0 := hcap.symm.trans h0
  let π : ProbabilityMeasure (Euclidean d) := ⟨(μ univ)⁻¹ • μ, ⟨by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel h0 (measure_ne_top μ univ)⟩⟩
  have hπs : (π : Measure (Euclidean d)) Kᶜ = 0 := by
    change ((μ univ)⁻¹ • μ) Kᶜ = 0
    simp only [Measure.smul_apply, hs, smul_eq_mul, mul_zero]
  have hπI : newtonianEnergy d (π : Measure (Euclidean d)) = (μ univ)⁻¹ := by
    change newtonianEnergy d ((μ univ)⁻¹ • μ) = _
    rw [newtonianEnergy_smul, hI, pow_two, mul_assoc,
      ENNReal.inv_mul_cancel h0 (measure_ne_top μ univ), mul_one]
  have hπIfin : newtonianEnergy d (π : Measure (Euclidean d)) ≠ ⊤ := by
    rw [hπI]
    exact ENNReal.inv_ne_top.mpr h0
  have hπmin (ρ : ProbabilityMeasure (Euclidean d)) (hρs : (ρ : Measure (Euclidean d)) Kᶜ = 0) :
      newtonianEnergy d (π : Measure (Euclidean d)) ≤ newtonianEnergy d (ρ : Measure (Euclidean d)) := by
    rw [hπI, hcap]
    exact newtonianMinimum_le_energy_of_supported d K hK ρ hρs
  have hp := probability_minimum_lower_contact_polar d hd K hK π hπs hπIfin hπmin
  apply le_antisymm _ bot_le
  calc
    newtonianCapacityOn d {x | x ∈ K ∧ newtonianPotential d μ x < 1} ≤
        newtonianCapacityOn d {x | x ∈ K ∧ newtonianPotential d (π : Measure (Euclidean d)) x <
          newtonianEnergy d (π : Measure (Euclidean d))} := by
      apply newtonianCapacityOn_mono d
      intro x hx
      refine ⟨hx.1, ?_⟩
      change newtonianPotential d ((μ univ)⁻¹ • μ) x < _
      rw [newtonianPotential_smul, hπI]
      simpa only [mul_one, one_mul, mul_comm] using ENNReal.mul_lt_mul_left
        (ENNReal.inv_ne_zero.mpr (measure_ne_top μ univ)) (ENNReal.inv_ne_top.mpr h0) hx.2
    _ = 0 := hp

theorem capacitary_source_contact_polar
    (d : ℕ) (hd : 3 ≤ d) (K : Set (Euclidean d)) (hK : MeasurableSet K)
    (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    (hs : μ Kᶜ = 0) (hI : newtonianEnergy d μ = μ univ)
    (hcap : μ univ = newtonianCapacityOn d K)
    (hU : ∀ x, newtonianPotential d μ x ≤ 1) :
    newtonianCapacityOn d {x | x ∈ K ∧ newtonianPotential d μ x ≠ 1} = 0 := by
  apply le_antisymm _ bot_le
  calc
    newtonianCapacityOn d {x | x ∈ K ∧ newtonianPotential d μ x ≠ 1} ≤
        newtonianCapacityOn d {x | x ∈ K ∧ newtonianPotential d μ x < 1} :=
      newtonianCapacityOn_mono d (fun x hx => ⟨hx.1, lt_of_le_of_ne (hU x) hx.2⟩)
    _ = 0 := capacitary_source_lower_contact_polar d hd K hK μ hs hI hcap


end HarmonicMeasure.Potential
