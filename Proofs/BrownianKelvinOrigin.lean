module

public import BrownianFarField
public import BrownianKelvinExtension

@[expose] public section


/-! The exact value at the removable Kelvin pole, derived from the genuine
relative far-field estimate and continuity/full support of actual volume. This
verifies the separate origin-value assertion in the paper's prefix proof. -/

set_option autoImplicit false
noncomputable section
namespace HarmonicMeasure.Heat
open HarmonicMeasure.Potential HarmonicMeasure.Reduction
open MeasureTheory Set Metric

theorem exists_uniform_kelvin_origin_error (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : Set (Ambient d)) (hK : IsCompact K),
      K ⊆ closedBall (0 : Ambient d) (1 / 2) →
      ∀ (A : Set (Ambient d)), MeasurableSet A →
      ∀ (x : Ambient d), x ≠ 0 → ‖x‖ < 1 / 4 →
        |kelvinTransform d (hittingProbability d Kᶜ hK.isClosed.isOpen_compl A) x -
          (newtonianCoefficient d).toReal * (canonicalCapacitaryMeasure d hd K hK).real A| ≤
        C * (newtonianCoefficient d).toReal * (canonicalCapacitaryMeasure d hd K hK).real A * ‖x‖ := by
  obtain ⟨C, hC, hfar⟩ := exists_uniform_hitting_far_field_estimate d hd
  refine ⟨C, hC, ?_⟩
  intro K hK hHalf A hA x hx0 hxSmall
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  let R := ‖x‖⁻¹
  have hR : 4 < R := by
    simpa only [one_div, inv_inv] using
      (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 1 / 4) hnx).mpr hxSmall
  have hPoint := hfar K hK hHalf A hA R hR (unitInversion d x) (norm_unitInversion d x)
  rw [ENNReal.toReal_mul] at hPoint
  have hW : 0 < kelvinWeight d x := Real.rpow_pos_of_pos hnx _
  have hWL := kelvinWeight_mul_sphereLevel d hd hx0
  change |kelvinWeight d x * hittingProbability d Kᶜ hK.isClosed.isOpen_compl A (unitInversion d x) -
    (newtonianCoefficient d).toReal * (canonicalCapacitaryMeasure d hd K hK A).toReal| ≤ _
  calc
    _ = kelvinWeight d x *
        |hittingProbability d Kᶜ hK.isClosed.isOpen_compl A (unitInversion d x) -
          (newtonianSphereLevel d R).toReal * (canonicalCapacitaryMeasure d hd K hK A).toReal| := by
      rw [← hWL, mul_assoc, ← mul_sub, abs_mul, abs_of_pos hW]
    _ ≤ kelvinWeight d x * ((C / R) * ((newtonianSphereLevel d R).toReal *
        (canonicalCapacitaryMeasure d hd K hK A).toReal)) :=
      mul_le_mul_of_nonneg_left hPoint hW.le
    _ = C * (kelvinWeight d x * (newtonianSphereLevel d R).toReal) *
        (canonicalCapacitaryMeasure d hd K hK A).toReal * ‖x‖ := by
      dsimp only [R]
      rw [div_inv_eq_mul]
      ring
    _ = _ := by rw [hWL]; rfl

end HarmonicMeasure.Heat
