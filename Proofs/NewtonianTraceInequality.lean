module

public import FiniteEnergyPairing

@[expose] public section


/-! Genuine finite-energy trace inequality for every compact smooth test.
The signed test charge is embedded in the actual heat-density Hilbert
space. Its squared norm is proved equal to the literal Dirichlet integral
by the normalized fundamental solution and compact integration by parts.
Hilbert Cauchy--Schwarz then gives the trace estimate; no H1 property of
the tested measure's potential is postulated. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open HarmonicMeasure.Reduction
open scoped Topology ContDiff ENNReal

namespace HarmonicMeasure.Potential

theorem exists_testCharge_heatElement (d : ℕ) (hd : 3 ≤ d)
    {φ : Euclidean d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    ∃ T : Lp ℝ 2 (newtonianHeatMeasure d),
      ‖T‖ ^ 2 = (∫ x, ‖gradient φ x‖ ^ 2) ∧
      ∀ (ν : Measure (Euclidean d)) [IsFiniteMeasure ν]
        (hIν : newtonianEnergy d ν ≠ ⊤),
        (∫ x, φ x ∂ν) = inner ℝ
          ((newtonianHeatDensity_memLp_two d hd ν hIν).toLp (newtonianHeatDensity d ν)) T := by
  let _ := (isFinite_testCharges d hφ hc).1
  let _ := (isFinite_testCharges d hφ hc).2
  let μp := positiveTestCharge d φ
  let μn := negativeTestCharge d φ
  have hIp : newtonianEnergy d μp ≠ ⊤ := (testCharges_energy_ne_top d hd hφ hc).1
  have hIn : newtonianEnergy d μn ≠ ⊤ := (testCharges_energy_ne_top d hd hφ hc).2
  let A := (newtonianHeatDensity_memLp_two d hd μp hIp).toLp (newtonianHeatDensity d μp)
  let B := (newtonianHeatDensity_memLp_two d hd μn hIn).toLp (newtonianHeatDensity d μn)
  have hPair (ν : Measure (Euclidean d)) [IsFiniteMeasure ν]
      (hIν : newtonianEnergy d ν ≠ ⊤) :
      (∫ x, φ x ∂ν) = inner ℝ
        ((newtonianHeatDensity_memLp_two d hd ν hIν).toLp (newtonianHeatDensity d ν)) (A - B) := by
    rw [inner_sub_right]
    rw [integral_test_eq_mixed_difference d hd ν hIν hφ hc]
    rw [newtonianMixedEnergy_toReal_eq_inner_heatDensity d hd ν μp hIν hIp,
      newtonianMixedEnergy_toReal_eq_inner_heatDensity d hd ν μn hIν hIn]
  refine ⟨A - B, ?_, ?_⟩
  · have hp : (∫ x, φ x ∂μp) = inner ℝ A (A - B) := hPair μp hIp
    have hn : (∫ x, φ x ∂μn) = inner ℝ B (A - B) := hPair μn hIn
    calc
      ‖A - B‖ ^ 2 = inner ℝ A (A - B) - inner ℝ B (A - B) := by
        rw [←inner_sub_left, real_inner_self_eq_norm_sq]
      _ = (∫ x, φ x ∂μp) - (∫ x, φ x ∂μn) := by rw [hp, hn]
      _ = ∫ x, ‖gradient φ x‖ ^ 2 := integral_testCharge_difference d hφ hc
  · intro ν hν hIν
    exact hPair ν hIν

theorem integral_test_sq_le_newtonianEnergy_mul_dirichlet
    (d : ℕ) (hd : 3 ≤ d) (ν : Measure (Euclidean d)) [IsFiniteMeasure ν]
    (hIν : newtonianEnergy d ν ≠ ⊤)
    {φ : Euclidean d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    (∫ x, φ x ∂ν) ^ 2 ≤
      (newtonianEnergy d ν).toReal * (∫ x, ‖gradient φ x‖ ^ 2) := by
  obtain ⟨T, hT, hPair⟩ := exists_testCharge_heatElement d hd hφ hc
  let V := (newtonianHeatDensity_memLp_two d hd ν hIν).toLp (newtonianHeatDensity d ν)
  rw [hPair ν hIν, newtonianEnergy_toReal_eq_norm_heatDensity_sq d hd ν hIν,
    ←hT]
  calc
    inner ℝ V T ^ 2 = |inner ℝ V T| ^ 2 := (sq_abs _).symm
    _ ≤ (‖V‖ * ‖T‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm V T) 2
    _ = ‖V‖ ^ 2 * ‖T‖ ^ 2 := mul_pow _ _ 2


end HarmonicMeasure.Potential
