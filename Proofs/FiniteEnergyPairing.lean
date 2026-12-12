module

public import SignedTestCharge

@[expose] public section


/-! Actual Bochner pairings for finite Newtonian mixed energies.
Finiteness is proved before ENNReal values are converted to real values.
The compact-density change of measure is literal withDensity integration. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open HarmonicMeasure.Reduction
open scoped Topology ContDiff ENNReal

namespace HarmonicMeasure.Potential

theorem integrable_newtonianPotential_of_mixed_ne_top (d : ℕ)
    (μ ν : Measure (Euclidean d)) [IsFiniteMeasure ν]
    (hM : newtonianMixedEnergy d μ ν ≠ ⊤) :
    Integrable (fun x => (newtonianPotential d ν x).toReal) μ :=
  integrable_toReal_of_lintegral_ne_top
    (HarmonicMeasure.Heat.newtonianPotential_measurable d ν).aemeasurable hM

theorem newtonianMixedEnergy_toReal_eq_integral (d : ℕ)
    (μ ν : Measure (Euclidean d)) [IsFiniteMeasure ν]
    (hM : newtonianMixedEnergy d μ ν ≠ ⊤) :
    (newtonianMixedEnergy d μ ν).toReal =
      ∫ x, (newtonianPotential d ν x).toReal ∂μ := by
  have hi := integrable_newtonianPotential_of_mixed_ne_top d μ ν hM
  have hae : ∀ᵐ x ∂μ, newtonianPotential d ν x ≠ ⊤ :=
    (ae_lt_top (HarmonicMeasure.Heat.newtonianPotential_measurable d ν) hM).mono
      (fun _ hx => hx.ne)
  have he : ENNReal.ofReal (∫ x, (newtonianPotential d ν x).toReal ∂μ) =
      newtonianMixedEnergy d μ ν := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
    apply lintegral_congr_ae
    filter_upwards [hae] with x hx
    exact ENNReal.ofReal_toReal hx
  have h0 : 0 ≤ ∫ x, (newtonianPotential d ν x).toReal ∂μ :=
    integral_nonneg (fun _ => ENNReal.toReal_nonneg)
  simpa only [ENNReal.toReal_ofReal h0] using (congrArg ENNReal.toReal he).symm

theorem integral_compactDensityMeasure (d : ℕ) {f : Euclidean d → ℝ}
    (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (F : Euclidean d → ℝ) :
    (∫ x, F x ∂compactDensityMeasure d f) = ∫ x, f x * F x := by
  unfold compactDensityMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h0 _), smul_eq_mul]

theorem integral_testCharge_difference (d : ℕ) {φ : Euclidean d → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    (∫ x, φ x ∂positiveTestCharge d φ) - (∫ x, φ x ∂negativeTestCharge d φ) =
      ∫ x, ‖gradient φ x‖ ^ 2 := by
  have hp := testChargePositive_continuous d hφ
  have hn := testChargeNegative_continuous d hφ
  have hpi : Integrable (fun x => testChargePositive d φ x * φ x) :=
    (hp.mul hφ.continuous).integrable_of_hasCompactSupport
      (testChargePositive_hasCompactSupport d hc).mul_right
  have hni : Integrable (fun x => testChargeNegative d φ x * φ x) :=
    (hn.mul hφ.continuous).integrable_of_hasCompactSupport
      (testChargeNegative_hasCompactSupport d hc).mul_right
  change (∫ x, φ x ∂compactDensityMeasure d (testChargePositive d φ)) -
    (∫ x, φ x ∂compactDensityMeasure d (testChargeNegative d φ)) = _
  rw [integral_compactDensityMeasure d hp.measurable (fun _ => le_max_right _ _) φ,
    integral_compactDensityMeasure d hn.measurable (fun _ => le_max_right _ _) φ,
    ←integral_sub hpi hni]
  calc
    _ = ∫ x, φ x * testChargeDensity d φ x := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change testChargePositive d φ x * φ x - testChargeNegative d φ x * φ x = _
        rw [←sub_mul, testCharge_parts_difference, mul_comm]
    _ = _ := testCharge_energy_pairing d hφ hc

theorem integral_test_eq_mixed_difference (d : ℕ) (hd : 3 ≤ d)
    (ν : Measure (Euclidean d)) [IsFiniteMeasure ν]
    (hIν : newtonianEnergy d ν ≠ ⊤)
    {φ : Euclidean d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    (∫ x, φ x ∂ν) =
      (newtonianMixedEnergy d ν (positiveTestCharge d φ)).toReal -
        (newtonianMixedEnergy d ν (negativeTestCharge d φ)).toReal := by
  let _ := (isFinite_testCharges d hφ hc).1
  let _ := (isFinite_testCharges d hφ hc).2
  have hp := newtonianMixedEnergy_ne_top_of_finite_energy d hd ν
    (positiveTestCharge d φ) hIν (testCharges_energy_ne_top d hd hφ hc).1
  have hn := newtonianMixedEnergy_ne_top_of_finite_energy d hd ν
    (negativeTestCharge d φ) hIν (testCharges_energy_ne_top d hd hφ hc).2
  rw [newtonianMixedEnergy_toReal_eq_integral d ν (positiveTestCharge d φ) hp,
    newtonianMixedEnergy_toReal_eq_integral d ν (negativeTestCharge d φ) hn,
    ←integral_sub (integrable_newtonianPotential_of_mixed_ne_top d ν _ hp)
      (integrable_newtonianPotential_of_mixed_ne_top d ν _ hn)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => (testCharge_potential_difference d hd hφ hc x).symm

theorem newtonianMixedEnergy_toReal_eq_inner_heatDensity (d : ℕ) (hd : 3 ≤ d)
    (μ ν : Measure (Euclidean d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hIμ : newtonianEnergy d μ ≠ ⊤) (hIν : newtonianEnergy d ν ≠ ⊤) :
    (newtonianMixedEnergy d μ ν).toReal =
      inner ℝ ((newtonianHeatDensity_memLp_two d hd μ hIμ).toLp (newtonianHeatDensity d μ))
        ((newtonianHeatDensity_memLp_two d hd ν hIν).toLp (newtonianHeatDensity d ν)) := by
  have h0 : 0 ≤ inner ℝ
      ((newtonianHeatDensity_memLp_two d hd μ hIμ).toLp (newtonianHeatDensity d μ))
      ((newtonianHeatDensity_memLp_two d hd ν hIν).toLp (newtonianHeatDensity d ν)) := by
    rw [←integral_mul_eq_inner_toLp_real (newtonianHeatMeasure d)]
    apply integral_nonneg_of_ae
    filter_upwards [newtonianHeatDensity_nonneg_ae d μ, newtonianHeatDensity_nonneg_ae d ν]
      with p hp hq
    exact mul_nonneg hp hq
  rw [newtonianMixedEnergy_eq_ofReal_inner_heatDensity d hd μ ν hIμ hIν,
    ENNReal.toReal_ofReal h0]

theorem newtonianEnergy_toReal_eq_norm_heatDensity_sq (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Euclidean d)) [IsFiniteMeasure μ] (hI : newtonianEnergy d μ ≠ ⊤) :
    (newtonianEnergy d μ).toReal =
      ‖(newtonianHeatDensity_memLp_two d hd μ hI).toLp (newtonianHeatDensity d μ)‖ ^ 2 := by
  rw [newtonianEnergy_eq_ofReal_norm_heatDensity_sq d hd μ hI,
    ENNReal.toReal_ofReal (sq_nonneg _)]


end HarmonicMeasure.Potential
