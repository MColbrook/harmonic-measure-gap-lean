module

public import BrownianTwoRadiusEstimate
public import PrefixRatioAlgebra
public import NewtonianCanonicalProbability

@[expose] public section


/-! Genuine normalized landing-law comparison at the inner sphere, including
zero target mass, with a dimensional two-radius error. No desired comparison or
stationary law is supplied as input. -/

set_option autoImplicit false
noncomputable section
namespace HarmonicMeasure.Potential
open MeasureTheory

theorem sphereLevel_mass_eq_probability_mean (d : ℕ) (hd : 3 ≤ d)
    (K : Set (Euclidean d)) (hK : IsCompact K) (hcap : newtonianCapacityOn d K ≠ 0)
    (R : ℝ) (A : Set (Euclidean d)) :
    (newtonianSphereLevel d R * canonicalCapacitaryMeasure d hd K hK A).toReal =
      (newtonianSphereLevel d R * newtonianCapacityOn d K).toReal *
        (canonicalEquilibriumProbability d hd K hK hcap : Measure (Euclidean d)).real A := by
  rw [canonicalCapacitaryMeasure_eq_capacity_smul_probability d hd K hK hcap]
  simp only [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, Measure.real_def]
  ring

end HarmonicMeasure.Potential
namespace HarmonicMeasure.Heat
open HarmonicMeasure.Potential HarmonicMeasure.Reduction
open MeasureTheory Set Metric

theorem exists_uniform_near_one_inner_comparison (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : Set (Ambient d)) (hK : IsCompact K),
      K ⊆ closedBall (0 : Ambient d) (1 / 2) →
      ∀ (hcap : newtonianCapacityOn d K ≠ 0),
      ∀ (E : Set (Ambient d)) (hE : IsCompact E), K ⊆ E →
      ∀ (R S : ℝ), 4 < R → R < S → E ∩ ball (0 : Ambient d) S ⊆ K →
      let δ := C * (1 / R + (R / S) ^ (d - 2))
      δ ≤ 1 / 4 →
      ∀ (A : Set (Ambient d)), MeasurableSet A → A ⊆ K →
      ∀ (x : Ambient d), ‖x‖ = R →
        (1 - 4 * δ) * (canonicalEquilibriumProbability d hd K hK hcap : Measure (Ambient d)).real A *
          hittingProbability d Eᶜ hE.isClosed.isOpen_compl K x ≤
            hittingProbability d Eᶜ hE.isClosed.isOpen_compl A x ∧
        hittingProbability d Eᶜ hE.isClosed.isOpen_compl A x ≤
          (1 + 4 * δ) * (canonicalEquilibriumProbability d hd K hK hcap : Measure (Ambient d)).real A *
            hittingProbability d Eᶜ hE.isClosed.isOpen_compl K x := by
  obtain ⟨C, hC, h⟩ := exists_uniform_two_radius_hitting_estimate d hd
  refine ⟨C, hC, ?_⟩
  intro K hK hHalf hcap E hE hKE R S hR hRS hLocal
  dsimp only
  intro hδsmall A hA hAK x hx
  let π := canonicalEquilibriumProbability d hd K hK hcap
  have hπK : (π : Measure (Ambient d)).real K = 1 := by
    have hs := canonicalEquilibriumProbability_carried d hd K hK hcap
    have hh := measure_add_measure_compl (μ := (π : Measure (Ambient d))) hK.isClosed.measurableSet
    rw [hs, add_zero, measure_univ] at hh
    change ((π : Measure (Ambient d)) K).toReal = 1
    rw [hh]
    rfl
  have hAerr := h K hK hHalf E hE hKE R S hR hRS hLocal A hA hAK x hx
  have hKerr := h K hK hHalf E hE hKE R S hR hRS hLocal K hK.isClosed.measurableSet (subset_refl _) x hx
  rw [sphereLevel_mass_eq_probability_mean d hd K hK hcap R A] at hAerr
  rw [sphereLevel_mass_eq_probability_mean d hd K hK hcap R K, hπK, mul_one] at hKerr
  apply normalized_comparison_of_relative_errors _ _ _ _ _ ENNReal.toReal_nonneg ENNReal.toReal_nonneg _ hδsmall hAerr hKerr
  have hRp : 0 < R := by linarith
  have hSp : 0 < S := by linarith
  positivity

end HarmonicMeasure.Heat
