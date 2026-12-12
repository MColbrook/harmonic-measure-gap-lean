module

public import BrownianTwoRadiusEstimate
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section


/-! Literal one-third and two-thirds radii and the paper's quantitative error
scale. These are exact real powers, without rounding dimension exponents. -/

set_option autoImplicit false
noncomputable section
namespace HarmonicMeasure.Potential
open Filter
open scoped Topology

theorem prefix_radii_large {L : ℝ} (hL : 64 < L) :
    4 < L ^ (1 / 3 : ℝ) ∧ L ^ (1 / 3 : ℝ) < L ^ (2 / 3 : ℝ) := by
  have hLp : 0 < L := by linarith
  have hR : (L ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = L := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLp.le]
    norm_num
  have hRp : 0 ≤ L ^ (1 / 3 : ℝ) := Real.rpow_nonneg hLp.le _
  refine ⟨?_, Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)⟩
  nlinarith [sq_nonneg (L ^ (1 / 3 : ℝ) - 4)]

theorem prefix_radii_error_identity (d : ℕ) {L : ℝ} (hL : 0 < L) :
    1 / L ^ (1 / 3 : ℝ) + (L ^ (1 / 3 : ℝ) / L ^ (2 / 3 : ℝ)) ^ (d - 2) =
      L ^ (-1 / 3 : ℝ) + L ^ (-((d - 2 : ℕ) : ℝ) / 3) := by
  congr 1
  · rw [one_div, ← Real.rpow_neg hL.le]
    congr 1
    ring
  · rw [← Real.rpow_sub hL, ← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    congr 1
    ring

theorem prefix_error_scale_tendsto_zero (d : ℕ) (hd : 3 ≤ d) (C : ℝ) :
    Tendsto (fun L : ℝ => C * (L ^ (-1 / 3 : ℝ) + L ^ (-((d - 2 : ℕ) : ℝ) / 3)))
      atTop (𝓝 0) := by
  have hq : (0 : ℝ) < ((d - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 2 by omega)
  have h1 := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)
  have hq0 := tendsto_rpow_neg_atTop (div_pos hq (by norm_num : (0 : ℝ) < 3))
  simpa only [neg_div, add_zero, mul_zero] using (h1.add hq0).const_mul C

end HarmonicMeasure.Potential
namespace HarmonicMeasure.Heat
open HarmonicMeasure.Potential HarmonicMeasure.Reduction
open MeasureTheory Set Metric

/-- The actual two-radius landing error with the paper's literal L powers. -/
theorem exists_uniform_one_third_hitting_estimate (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : Set (Ambient d)) (hK : IsCompact K),
      K ⊆ closedBall (0 : Ambient d) (1 / 2) →
      ∀ (E : Set (Ambient d)) (hE : IsCompact E), K ⊆ E →
      ∀ (L : ℝ), 64 < L → E ∩ ball (0 : Ambient d) (L ^ (2 / 3 : ℝ)) ⊆ K →
      ∀ (A : Set (Ambient d)), MeasurableSet A → A ⊆ K →
      ∀ (x : Ambient d), ‖x‖ = L ^ (1 / 3 : ℝ) →
        |hittingProbability d Eᶜ hE.isClosed.isOpen_compl A x -
          (newtonianSphereLevel d (L ^ (1 / 3 : ℝ)) * canonicalCapacitaryMeasure d hd K hK A).toReal| ≤
        (C * (L ^ (-1 / 3 : ℝ) + L ^ (-((d - 2 : ℕ) : ℝ) / 3))) *
          (newtonianSphereLevel d (L ^ (1 / 3 : ℝ)) * canonicalCapacitaryMeasure d hd K hK A).toReal := by
  obtain ⟨C, hC, h⟩ := exists_uniform_two_radius_hitting_estimate d hd
  refine ⟨C, hC, ?_⟩
  intro K hK hHalf E hE hKE L hL hLocal A hA hAK x hx
  obtain ⟨hR, hRS⟩ := prefix_radii_large hL
  have hp := h K hK hHalf E hE hKE (L ^ (1 / 3 : ℝ)) (L ^ (2 / 3 : ℝ)) hR hRS hLocal A hA hAK x hx
  rwa [prefix_radii_error_identity d (by linarith : 0 < L)] at hp

end HarmonicMeasure.Heat
