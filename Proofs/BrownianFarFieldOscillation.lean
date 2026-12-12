module

public import BrownianKelvinExtension

@[expose] public section


/-! Uniform same-radius oscillation of the literal Brownian landing function.
This derives the relative scale from actual bounded Kelvin removability and
its genuine harmonic derivative estimate. -/

set_option autoImplicit false
noncomputable section
namespace HarmonicMeasure.Heat
open HarmonicMeasure.Potential HarmonicMeasure.Reduction
open MeasureTheory Set Metric

theorem exists_uniform_hitting_far_sphere_oscillation (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : Set (Ambient d)) (hK : IsCompact K),
      K ⊆ closedBall (0 : Ambient d) (1 / 2) →
      ∀ (A : Set (Ambient d)), MeasurableSet A →
      ∀ (R : ℝ), 4 < R → ∀ (x y : Ambient d), ‖x‖ = R → ‖y‖ = R →
        |hittingProbability d Kᶜ hK.isClosed.isOpen_compl A x -
          hittingProbability d Kᶜ hK.isClosed.isOpen_compl A y| ≤
        (C / R) * (newtonianSphereLevel d R * canonicalCapacitaryMeasure d hd K hK A).toReal := by
  obtain ⟨D, hD, hfirst⟩ := exists_uniform_kelvin_hitting_first_order_bound d hd
  refine ⟨2 * D, by linarith, ?_⟩
  intro K hK hHalf A hA R hR4 x y hx hy
  have hR : 0 < R := by linarith
  have hx0 : x ≠ 0 := by intro h; rw [h, norm_zero] at hx; linarith
  have hy0 : y ≠ 0 := by intro h; rw [h, norm_zero] at hy; linarith
  obtain ⟨v, _, _, heq, hv⟩ := hfirst K hK hHalf A hA
  let f := hittingProbability d Kᶜ hK.isClosed.isOpen_compl A
  let a := unitInversion d x
  let b := unitInversion d y
  let W := (R⁻¹) ^ (2 - (d : ℝ))
  have hW : 0 < W := Real.rpow_pos_of_pos (inv_pos.mpr hR) _
  have hsmall : R⁻¹ < (1 / 4 : ℝ) := by rw [inv_lt_iff_one_lt_mul₀ hR]; linarith
  have hna : ‖a‖ = R⁻¹ := by dsimp [a]; rw [norm_unitInversion, hx]
  have hnb : ‖b‖ = R⁻¹ := by dsimp [b]; rw [norm_unitInversion, hy]
  have ha : a ∈ ball (0 : Ambient d) (1 / 4 : ℝ) := mem_ball_zero_iff.mpr (hna.trans_lt hsmall)
  have hb : b ∈ ball (0 : Ambient d) (1 / 4 : ℝ) := mem_ball_zero_iff.mpr (hnb.trans_lt hsmall)
  have ha0 : a ≠ 0 := unitInversion_ne_zero d hx0
  have hb0 : b ≠ 0 := unitInversion_ne_zero d hy0
  have haH : a ∈ ball (0 : Ambient d) (1 / 2 : ℝ) \ {0} :=
    ⟨ball_subset_ball (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) ha, ha0⟩
  have hbH : b ∈ ball (0 : Ambient d) (1 / 2 : ℝ) \ {0} :=
    ⟨ball_subset_ball (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) hb, hb0⟩
  have hva : v a = W * f x := by
    rw [heq haH]
    change kelvinWeight d a * f (unitInversion d a) = W * f x
    rw [unitInversion_involutive d x]
    congr 1
    simp only [kelvinWeight, W, hna]
  have hvb : v b = W * f y := by
    rw [heq hbH]
    change kelvinWeight d b * f (unitInversion d b) = W * f y
    rw [unitInversion_involutive d y]
    congr 1
    simp only [kelvinWeight, W, hnb]
  have hWL : W * (newtonianSphereLevel d R).toReal = (newtonianCoefficient d).toReal := by
    simpa only [kelvinWeight, hna, inv_inv, W] using kelvinWeight_mul_sphereLevel d hd ha0
  have hpair : |v a - v b| ≤
      2 * D * (newtonianCoefficient d).toReal * (canonicalCapacitaryMeasure d hd K hK).real A * R⁻¹ := by
    have hax := hv a ha
    have hby := hv b hb
    rw [hna] at hax
    rw [hnb] at hby
    calc
      |v a - v b| ≤ |v a - v 0| + |v b - v 0| := by
        simpa only [abs_sub_comm (v 0) (v b)] using abs_sub_le (v a) (v 0) (v b)
      _ ≤ _ := by linarith
  change |f x - f y| ≤ (2 * D / R) * (newtonianSphereLevel d R * canonicalCapacitaryMeasure d hd K hK A).toReal
  rw [ENNReal.toReal_mul]
  apply le_of_mul_le_mul_left _ hW
  calc
    W * |f x - f y| = |W * f x - W * f y| := by rw [← mul_sub, abs_mul, abs_of_pos hW]
    _ = |v a - v b| := by rw [hva, hvb]
    _ ≤ 2 * D * (newtonianCoefficient d).toReal * (canonicalCapacitaryMeasure d hd K hK).real A * R⁻¹ := hpair
    _ = W * ((2 * D / R) * ((newtonianSphereLevel d R).toReal * (canonicalCapacitaryMeasure d hd K hK A).toReal)) := by
      rw [← hWL]
      change 2 * D * (W * (newtonianSphereLevel d R).toReal) * (canonicalCapacitaryMeasure d hd K hK A).toReal * R⁻¹ = _
      ring

end HarmonicMeasure.Heat
