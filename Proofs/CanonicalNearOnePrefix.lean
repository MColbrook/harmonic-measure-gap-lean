module

public import CanonicalHomotheticNearOne
public import SelfSimilarLargeIsolation
public import HarmonicMeasure.SpatialPrefixComparison

@[expose] public section


/-! Quantitative near-one comparison for the literal canonical equilibrium law
of the actual strongly separated homothetic attractor. The dimensional constant
and threshold precede the alphabet, system, word and Borel target. -/

set_option autoImplicit false
noncomputable section
universe u
namespace HarmonicMeasure.Heat
open HarmonicMeasure.Potential HarmonicMeasure.SelfSimilar HarmonicMeasure.Reduction
open MeasureTheory Set Metric Filter
open scoped ENNReal Topology

theorem exists_dimensional_near_one_spatial_prefix_comparison (d : ℕ) [NeZero d] (hd : 3 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧
      Tendsto (fun L : ℝ => C * (L ^ (-1 / 3 : ℝ) + L ^ (-((d - 2 : ℕ) : ℝ) / 3))) atTop (𝓝 0) ∧
      ∃ L₀ : ℝ, 64 < L₀ ∧ ∀ (L : ℝ), L₀ ≤ L →
        let ε := C * (L ^ (-1 / 3 : ℝ) + L ^ (-((d - 2 : ℕ) : ℝ) / 3))
        0 ≤ ε ∧ ε < 1 ∧
        ∀ (I : Type u) [Fintype I] [TopologicalSpace I] [DiscreteTopology I],
        ∀ (S : SimilaritySystem I (Ambient d)),
        (∀ i y, S.maps i y = S.maps i 0 + (Dilation.ratio (S.maps i) : ℝ) • y) →
        ball (0 : Ambient d) L ⊆ S.carrier →
        S.attractor ⊆ closedBall (0 : Ambient d) (1 / 2) →
        ∀ (hcap : newtonianCapacityOn d S.attractor ≠ 0),
          S.SpatialPrefixComparison
            (canonicalEquilibriumProbability d hd S.attractor S.attractor_compact hcap : Measure (Ambient d))
              (1 - ε) (1 + ε) := by
  obtain ⟨C, hC, L₀, hL₀, hHomothetic⟩ := exists_uniform_homothetic_near_one_comparison d hd
  refine ⟨C, hC, prefix_error_scale_tendsto_zero d hd C, L₀, hL₀, ?_⟩
  intro L hL
  obtain ⟨hε0, hε1, hComp⟩ := hHomothetic L hL
  refine ⟨hε0, hε1, ?_⟩
  intro I _ _ _ S hHom hB hHalf hcap
  let ε := C * (L ^ (-1 / 3 : ℝ) + L ^ (-((d - 2 : ℕ) : ℝ) / 3))
  let μ : Measure (Ambient d) := canonicalEquilibriumProbability d hd S.attractor S.attractor_compact hcap
  have hWord (w : List I) (A : Set (Ambient d)) (hA : MeasurableSet A) (hAK : A ⊆ S.attractor) :
      ENNReal.ofReal (1 - ε) * μ A * μ (S.attractorCylinder w) ≤ μ (S.wordMap w '' A) ∧
      μ (S.wordMap w '' A) ≤ ENNReal.ofReal (1 + ε) * μ A * μ (S.attractorCylinder w) := by
    have hr := selfSimilar_wordRatio_ne_zero d S w
    let e := positiveHomothety d (S.wordMap w 0) (S.wordRatio w) hr
    have heK : e '' S.attractor = S.attractorCylinder w :=
      (selfSimilar_attractorCylinder_eq_homothetic_image d S hHom w hr).symm
    have heA : e '' A = S.wordMap w '' A := by
      dsimp only [e]
      rw [← selfSimilar_wordMap_eq_positiveHomothety d S hHom w hr]
    have hLE : e '' S.attractor ⊆ S.attractor := by
      rw [heK, ← S.attractor_inter_cylinderSet]
      exact inter_subset_left
    have hLocal := selfSimilar_attractor_one_third_isolation d S hHom L (hL₀.trans_le hL) hB w hr
    have hh := hComp S.attractor S.attractor_compact hHalf hcap (S.wordMap w 0) (S.wordRatio w) hr
      S.attractor S.attractor_compact hcap hLE hLocal A hA hAK
    change ENNReal.ofReal (1 - ε) * μ A * μ (e '' S.attractor) ≤ μ (e '' A) ∧
      μ (e '' A) ≤ ENNReal.ofReal (1 + ε) * μ A * μ (e '' S.attractor) at hh
    rwa [heA, heK] at hh
  constructor
  · intro w A hA hAK
    calc
      ENNReal.ofReal (1 - ε) * μ (S.attractorCylinder w) * μ A =
          ENNReal.ofReal (1 - ε) * μ A * μ (S.attractorCylinder w) := by ring
      _ ≤ μ (S.wordMap w '' A) := (hWord w A hA hAK).1
  · intro w A hA hAK
    calc
      μ (S.wordMap w '' A) ≤ ENNReal.ofReal (1 + ε) * μ A * μ (S.attractorCylinder w) := (hWord w A hA hAK).2
      _ = ENNReal.ofReal (1 + ε) * μ (S.attractorCylinder w) * μ A := by ring

end HarmonicMeasure.Heat
