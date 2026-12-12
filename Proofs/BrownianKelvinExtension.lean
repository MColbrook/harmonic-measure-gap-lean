module

public import BoundedHarmonicExtension
public import HilbertHarmonicFirstOrder
public import BrownianKelvinBound

@[expose] public section


/-! An actual removable Kelvin hitting function with a single dimensional
first-order constant. The conclusion contains the genuine Brownian landing
function, not an assumed harmonic representative. -/

set_option autoImplicit false
namespace HarmonicMeasure.Heat
open HarmonicMeasure.Potential HarmonicMeasure.Reduction
open PDE MeasureTheory Set Metric
open scoped Laplacian

/-- Smooth removal and uniform first-order control for every compact half-ball
source and Borel target. The source may be polar and the target may have zero
capacitary mass. -/
theorem exists_uniform_kelvin_hitting_first_order_bound (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : Set (Ambient d)) (hK : IsCompact K),
      K ⊆ closedBall (0 : Ambient d) (1 / 2) →
      ∀ (A : Set (Ambient d)), MeasurableSet A →
      ∃ v : Ambient d → ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) v (ball 0 (1 / 2 : ℝ)) ∧
        (∀ x ∈ ball 0 (1 / 2 : ℝ), Δ v x = 0) ∧
        EqOn v (kelvinTransform d (hittingProbability d Kᶜ hK.isClosed.isOpen_compl A))
          (ball 0 (1 / 2 : ℝ) \ {0}) ∧
        (∀ x ∈ ball 0 (1 / 4 : ℝ), |v x - v 0| ≤
          C * (newtonianCoefficient d).toReal *
            (canonicalCapacitaryMeasure d hd K hK).real A * ‖x‖) := by
  obtain ⟨B, hB, hbound⟩ := exists_uniform_kelvin_hitting_bound d hd
  obtain ⟨D, hD, hfirst⟩ := exists_hilbert_harmonic_first_order_constant d (by omega)
  refine ⟨max 1 (D * B), le_max_left _ _, ?_⟩
  intro K hK hHalf A hA
  let f := kelvinTransform d (hittingProbability d Kᶜ hK.isClosed.isOpen_compl A)
  let M := B * (newtonianCoefficient d).toReal *
    (canonicalCapacitaryMeasure d hd K hK).real A
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg (by linarith) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) f (ball 0 1 \ {0}) :=
    kelvin_hitting_contDiffOn d hd K hK hHalf A hA
  have hΔ : ∀ x ∈ ball (0 : Ambient d) 1 \ {0}, Δ f x = 0 := by
    intro x hx
    exact ((kelvin_hitting_harmonicOnNhd d hd K hK hHalf A hA) x hx).2.eq_of_nhds
  have habs : ∀ x ∈ ball (0 : Ambient d) 1 \ {0}, |f x| ≤ M := by
    intro x hx
    have hb := hbound K hK hHalf A hA x hx.2 (by simpa only [mem_ball, dist_zero_right] using hx.1)
    rw [abs_of_nonneg hb.1]
    exact hb.2
  obtain ⟨v, hv, hΔv, heq, hvB⟩ := exists_bounded_hilbert_harmonic_extension d hd f M hf hΔ habs
  refine ⟨v, hv, hΔv, heq, ?_⟩
  intro x hx
  have hb := hfirst v M hM hv hΔv hvB x hx
  calc
    |v x - v 0| ≤ D * M * ‖x‖ := hb
    _ = D * B * (newtonianCoefficient d).toReal *
        (canonicalCapacitaryMeasure d hd K hK).real A * ‖x‖ := by dsimp [M]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg x)
      apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
      exact mul_le_mul_of_nonneg_right (le_max_right 1 (D * B)) ENNReal.toReal_nonneg

end HarmonicMeasure.Heat
