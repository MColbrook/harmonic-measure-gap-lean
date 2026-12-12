module

public import PrefixErrorScale
public import BrownianNearOneInnerComparison

@[expose] public section


/-! The genuine dimension-only threshold and exact one-third error for the
inner-sphere normalized landing law. Error smallness is derived at infinity,
not passed as an extra assumption. Homothetic/cylinder transport is separate. -/

set_option autoImplicit false
noncomputable section
namespace HarmonicMeasure.Heat
open HarmonicMeasure.Potential HarmonicMeasure.Reduction
open Filter MeasureTheory Set Metric
open scoped Topology

theorem exists_uniform_one_third_inner_comparison (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ L₀ : ℝ, 64 < L₀ ∧
      ∀ (L : ℝ), L₀ ≤ L →
      let ε := C * (L ^ (-1 / 3 : ℝ) + L ^ (-((d - 2 : ℕ) : ℝ) / 3))
      0 ≤ ε ∧ ε < 1 ∧
      ∀ (K : Set (Ambient d)) (hK : IsCompact K),
        K ⊆ closedBall (0 : Ambient d) (1 / 2) →
        ∀ (hcap : newtonianCapacityOn d K ≠ 0),
        ∀ (E : Set (Ambient d)) (hE : IsCompact E), K ⊆ E →
        E ∩ ball (0 : Ambient d) (L ^ (2 / 3 : ℝ)) ⊆ K →
        ∀ (A : Set (Ambient d)), MeasurableSet A → A ⊆ K →
        ∀ (x : Ambient d), ‖x‖ = L ^ (1 / 3 : ℝ) →
          (1 - ε) * (canonicalEquilibriumProbability d hd K hK hcap : Measure (Ambient d)).real A *
            hittingProbability d Eᶜ hE.isClosed.isOpen_compl K x ≤
              hittingProbability d Eᶜ hE.isClosed.isOpen_compl A x ∧
          hittingProbability d Eᶜ hE.isClosed.isOpen_compl A x ≤
            (1 + ε) * (canonicalEquilibriumProbability d hd K hK hcap : Measure (Ambient d)).real A *
              hittingProbability d Eᶜ hE.isClosed.isOpen_compl K x := by
  obtain ⟨B, hB, h⟩ := exists_uniform_near_one_inner_comparison d hd
  have hlim := prefix_error_scale_tendsto_zero d hd B
  have hev : ∀ᶠ L : ℝ in atTop,
      B * (L ^ (-1 / 3 : ℝ) + L ^ (-((d - 2 : ℕ) : ℝ) / 3)) < 1 / 4 :=
    hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  obtain ⟨T, hT⟩ := eventually_atTop.mp hev
  refine ⟨4 * B, by linarith, max 65 T, by linarith [le_max_left (65 : ℝ) T], ?_⟩
  intro L hL
  have hLp : 0 < L := by linarith [le_max_left (65 : ℝ) T]
  have hL64 : 64 < L := by linarith [le_max_left (65 : ℝ) T]
  have hsmall := hT L ((le_max_right (65 : ℝ) T).trans hL)
  dsimp only
  refine ⟨by positivity, by nlinarith, ?_⟩
  intro K hK hHalf hcap E hE hKE hLocal A hA hAK x hx
  obtain ⟨hR, hRS⟩ := prefix_radii_large hL64
  have hδ : B * (1 / L ^ (1 / 3 : ℝ) +
      (L ^ (1 / 3 : ℝ) / L ^ (2 / 3 : ℝ)) ^ (d - 2)) ≤ 1 / 4 := by
    rw [prefix_radii_error_identity d hLp]
    exact hsmall.le
  have hp := h K hK hHalf hcap E hE hKE (L ^ (1 / 3 : ℝ)) (L ^ (2 / 3 : ℝ))
    hR hRS hLocal hδ A hA hAK x hx
  rw [prefix_radii_error_identity d hLp] at hp
  rw [← mul_assoc (4 : ℝ) B (L ^ (-1 / 3 : ℝ) + L ^ (-((d - 2 : ℕ) : ℝ) / 3))] at hp
  exact hp

end HarmonicMeasure.Heat
