module

public import BrownianLocalObstacleError

@[expose] public section


/-! The two genuine errors used in the paper's quantitative prefix comparison:
first-order far-field error and loss at the outer killing sphere. -/

set_option autoImplicit false
noncomputable section
open scoped ENNReal
namespace HarmonicMeasure.Potential
open MeasureTheory

theorem sphereLevel_mass_two_radius_ratio (d : ℕ) {R S : ℝ} (hR : 0 < R) (hS : 0 < S)
    (a : ℝ≥0∞) :
    (newtonianSphereLevel d S * a).toReal =
      (R / S) ^ (d - 2) * (newtonianSphereLevel d R * a).toReal := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul]
  simp only [newtonianSphereLevel, ENNReal.toReal_div, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hR.le, ENNReal.toReal_ofReal hS.le, div_pow]
  field_simp

end HarmonicMeasure.Potential
namespace HarmonicMeasure.Heat
open HarmonicMeasure.Potential HarmonicMeasure.Reduction
open MeasureTheory Set Metric

theorem exists_uniform_two_radius_hitting_estimate (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : Set (Ambient d)) (hK : IsCompact K),
      K ⊆ closedBall (0 : Ambient d) (1 / 2) →
      ∀ (E : Set (Ambient d)) (hE : IsCompact E), K ⊆ E →
      ∀ (R S : ℝ), 4 < R → R < S → E ∩ ball (0 : Ambient d) S ⊆ K →
      ∀ (A : Set (Ambient d)), MeasurableSet A → A ⊆ K →
      ∀ (x : Ambient d), ‖x‖ = R →
        |hittingProbability d Eᶜ hE.isClosed.isOpen_compl A x -
          (newtonianSphereLevel d R * canonicalCapacitaryMeasure d hd K hK A).toReal| ≤
        (C * (1 / R + (R / S) ^ (d - 2))) *
          (newtonianSphereLevel d R * canonicalCapacitaryMeasure d hd K hK A).toReal := by
  obtain ⟨B, hB, hfar⟩ := exists_uniform_hitting_far_field_estimate d hd
  obtain ⟨D, hD, hlocal⟩ := exists_uniform_local_obstacle_error d hd
  refine ⟨max B D, hB.trans (le_max_left _ _), ?_⟩
  intro K hK hHalf E hE hKE R S hR hRS hLocal A hA hAK x hx
  have hRp : 0 < R := by linarith
  have hSp : 0 < S := by linarith
  have hpoint := hlocal K hK hHalf E hE hKE S (by linarith) hLocal A hA hAK x
    (by rw [hx]; linarith) (by rwa [hx])
  have hfarpoint := abs_le.mp (hfar K hK hHalf A hA R hR x hx)
  let mR := (newtonianSphereLevel d R * canonicalCapacitaryMeasure d hd K hK A).toReal
  let mS := (newtonianSphereLevel d S * canonicalCapacitaryMeasure d hd K hK A).toReal
  have hmR : 0 ≤ mR := ENNReal.toReal_nonneg
  have hmS : 0 ≤ mS := ENNReal.toReal_nonneg
  have herror : |hittingProbability d Eᶜ hE.isClosed.isOpen_compl A x - mR| ≤
      (B / R) * mR + D * mS := by
    apply abs_le.mpr
    constructor <;> nlinarith [mul_nonneg (show 0 ≤ D by linarith) hmS]
  have hratio : mS = (R / S) ^ (d - 2) * mR :=
    sphereLevel_mass_two_radius_ratio d hRp hSp _
  have ht : 0 ≤ (R / S) ^ (d - 2) := by positivity
  calc
    |hittingProbability d Eᶜ hE.isClosed.isOpen_compl A x - mR| ≤
        (B / R) * mR + D * mS := herror
    _ = (B / R + D * (R / S) ^ (d - 2)) * mR := by rw [hratio]; ring
    _ ≤ (max B D / R + max B D * (R / S) ^ (d - 2)) * mR := by
      apply mul_le_mul_of_nonneg_right _ hmR
      exact add_le_add (div_le_div_of_nonneg_right (le_max_left B D) hRp.le)
        (mul_le_mul_of_nonneg_right (le_max_right B D) ht)
    _ = _ := by ring

end HarmonicMeasure.Heat
