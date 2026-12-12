module

public import BrownianFarFieldOscillation
public import BrownianSphereMeanIntegral

@[expose] public section


/-! Relative far-field estimate for genuine Brownian hitting probabilities.
The ordinary sphere mean is a proved law identity; no asymptotic or desired
comparison appears among the assumptions. -/

set_option autoImplicit false
noncomputable section
namespace HarmonicMeasure.Heat
open HarmonicMeasure.Potential HarmonicMeasure.Reduction
open MeasureTheory Set Metric

theorem abs_sub_integral_le_of_probability_oscillation
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (S : Set X) (hS : μ Sᶜ = 0) (f : X → ℝ) (hf : Integrable f μ)
    (E : ℝ) (x : X) (hbound : ∀ y ∈ S, |f x - f y| ≤ E) :
    |f x - ∫ y, f y ∂μ| ≤ E := by
  have hSae : ∀ᵐ y ∂μ, y ∈ S := by simpa only [ae_iff] using! hS
  have hlo : ∀ᵐ y ∂μ, f x - E ≤ f y := by
    filter_upwards [hSae] with y hy
    have hb := (abs_le.mp (hbound y hy)).2
    linarith
  have hhi : ∀ᵐ y ∂μ, f y ≤ f x + E := by
    filter_upwards [hSae] with y hy
    have hb := (abs_le.mp (hbound y hy)).1
    linarith
  have hl := integral_mono_ae (integrable_const (f x - E)) hf hlo
  have hu := integral_mono_ae hf (integrable_const (f x + E)) hhi
  simp only [integral_const, probReal_univ, one_smul] at hl hu
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The paper's relative far-field error with one constant per dimension, in multiplication
form so that empty/polar sources and zero-mass Borel targets are included. -/
theorem exists_uniform_hitting_far_field_estimate (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : Set (Ambient d)) (hK : IsCompact K),
      K ⊆ closedBall (0 : Ambient d) (1 / 2) →
      ∀ (A : Set (Ambient d)), MeasurableSet A →
      ∀ (R : ℝ), 4 < R → ∀ (x : Ambient d), ‖x‖ = R →
        |hittingProbability d Kᶜ hK.isClosed.isOpen_compl A x -
          (newtonianSphereLevel d R * canonicalCapacitaryMeasure d hd K hK A).toReal| ≤
        (C / R) * (newtonianSphereLevel d R * canonicalCapacitaryMeasure d hd K hK A).toReal := by
  obtain ⟨C, hC, hosc⟩ := exists_uniform_hitting_far_sphere_oscillation d hd
  refine ⟨C, hC, ?_⟩
  intro K hK hHalf A hA R hR x hx
  have hRp : 0 < R := by linarith
  let θ := translatedUniformSphereMeasure d (by omega) 0 R
  let f := hittingProbability d Kᶜ hK.isClosed.isOpen_compl A
  have hcarried := translatedUniformSphereMeasure_carried d (by omega) 0 hRp
  have hKball : K ⊆ ball (0 : Ambient d) R := by
    intro y hy
    have hyb := mem_closedBall_zero_iff.mp (hHalf hy)
    exact mem_ball_zero_iff.mpr (by linarith)
  have he := abs_sub_integral_le_of_probability_oscillation θ
    (sphere (0 : Ambient d) R) hcarried f (hittingProbability_integrable d _ _ A hA θ)
    ((C / R) * (newtonianSphereLevel d R * canonicalCapacitaryMeasure d hd K hK A).toReal) x
    (fun y hy => hosc K hK hHalf A hA R hR x y hx (mem_sphere_zero_iff_norm.mp hy))
  rw [integral_hittingProbability_translatedUniformSphere d hd K hK 0 hRp hKball A hA] at he
  exact he

end HarmonicMeasure.Heat
