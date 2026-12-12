module

public import BrownianOneThirdInnerComparison
public import BrownianExteriorWeightedComparison

@[expose] public section


/-! The quantitative one-third inner comparison propagated to every exterior
starting point by the actual Brownian Borel restart law. -/

set_option autoImplicit false
noncomputable section
open scoped ENNReal
namespace HarmonicMeasure.Heat
open HarmonicMeasure.Potential HarmonicMeasure.Reduction
open MeasureTheory Set Metric

theorem exists_uniform_one_third_exterior_comparison (d : ℕ) (hd : 3 ≤ d) :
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
        ∀ (x : Ambient d), x ∉ closedBall (0 : Ambient d) (L ^ (1 / 3 : ℝ)) →
          ENNReal.ofReal (1 - ε) * (canonicalEquilibriumProbability d hd K hK hcap : Measure (Ambient d)) A *
            brownianExitLaw d Eᶜ hE.isClosed.isOpen_compl x K ≤
              brownianExitLaw d Eᶜ hE.isClosed.isOpen_compl x A ∧
          brownianExitLaw d Eᶜ hE.isClosed.isOpen_compl x A ≤
            ENNReal.ofReal (1 + ε) * (canonicalEquilibriumProbability d hd K hK hcap : Measure (Ambient d)) A *
              brownianExitLaw d Eᶜ hE.isClosed.isOpen_compl x K := by
  obtain ⟨C, hC, L₀, hL₀, hInner⟩ := exists_uniform_one_third_inner_comparison d hd
  refine ⟨C, hC, L₀, hL₀, ?_⟩
  intro L hL
  obtain ⟨hε0, hε1, hI⟩ := hInner L hL
  refine ⟨hε0, hε1, ?_⟩
  intro K hK hHalf hcap E hE hKE hLocal A hA hAK x hx
  let ε := C * (L ^ (-1 / 3 : ℝ) + L ^ (-((d - 2 : ℕ) : ℝ) / 3))
  have hεnonneg : 0 ≤ ε := hε0
  have hεlt : ε < 1 := hε1
  let π := canonicalEquilibriumProbability d hd K hK hcap
  let a := ENNReal.ofReal (1 - ε) * (π : Measure (Ambient d)) A
  let b := ENNReal.ofReal (1 + ε) * (π : Measure (Ambient d)) A
  have ha : a ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hb : b ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hR : 4 < L ^ (1 / 3 : ℝ) := (prefix_radii_large (hL₀.trans_le hL)).1
  have hKball : K ⊆ ball (0 : Ambient d) (L ^ (1 / 3 : ℝ)) := by
    intro y hy
    have hb := mem_closedBall_zero_iff.mp (hHalf hy)
    exact mem_ball_zero_iff.mpr (by linarith)
  apply brownianExitLaw_exterior_weighted_comparison d E K hE.isClosed hK _ hKball A hA hAK a b ha _ x hx
  intro y hy
  have hi := hI K hK hHalf hcap E hE hKE hLocal A hA hAK y (mem_sphere_zero_iff_norm.mp hy)
  constructor
  · apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ha (measure_ne_top _ _)) (measure_ne_top _ _)).mp
    simpa only [a, π, ENNReal.toReal_mul, ENNReal.toReal_ofReal (show 0 ≤ 1 - ε by linarith [hεlt]),
      hittingProbability, Measure.real_def] using hi.1
  · apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (ENNReal.mul_ne_top hb (measure_ne_top _ _))).mp
    simpa only [b, π, ENNReal.toReal_mul, ENNReal.toReal_ofReal (show 0 ≤ 1 + ε by linarith [hεnonneg]),
      hittingProbability, Measure.real_def] using hi.2

end HarmonicMeasure.Heat
