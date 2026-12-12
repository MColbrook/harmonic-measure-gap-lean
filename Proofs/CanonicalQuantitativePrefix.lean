module

public import CanonicalNearOnePrefix
public import CanonicalPrefixPositive

@[expose] public section


/-! Full quantitative canonical prefix conclusion: every prefix has positive
mass, literal normalized Borel quotient bounds, and an actual uniform positive
adjacent mass ratio. The accepted list convention is reversed: i::w denotes
physical descendant wi. No positivity or prefix comparison is assumed. -/

set_option autoImplicit false
noncomputable section
universe u
namespace HarmonicMeasure.Heat
open HarmonicMeasure.Potential HarmonicMeasure.SelfSimilar HarmonicMeasure.Reduction
open MeasureTheory Set Metric Filter
open scoped ENNReal Topology

theorem exists_dimensional_quantitative_prefix_comparison (d : ℕ) [NeZero d] (hd : 3 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧
      Tendsto (fun L : ℝ => C * (L ^ (-1 / 3 : ℝ) + L ^ (-((d - 2 : ℕ) : ℝ) / 3))) atTop (𝓝 0) ∧
      ∃ L₀ : ℝ, 64 < L₀ ∧ ∀ (L : ℝ), L₀ ≤ L →
        let ε := C * (L ^ (-1 / 3 : ℝ) + L ^ (-((d - 2 : ℕ) : ℝ) / 3))
        0 ≤ ε ∧ ε < 1 ∧
        ∀ (I : Type u) [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
          [MeasurableSpace I] [BorelSpace I],
        ∀ (S : SimilaritySystem I (Ambient d)),
        (∀ i y, S.maps i y = S.maps i 0 + (Dilation.ratio (S.maps i) : ℝ) • y) →
        closedBall (0 : Ambient d) L ⊆ S.carrier →
        (∀ i, S.maps i '' closedBall (0 : Ambient d) L ⊆ ball (0 : Ambient d) 1) →
        S.attractor ⊆ closedBall (0 : Ambient d) (1 / 2) →
        ∀ (hcap : newtonianCapacityOn d S.attractor ≠ 0),
          let μ : Measure (Ambient d) := canonicalEquilibriumProbability d hd S.attractor S.attractor_compact hcap
          (∀ w : List I, 0 < μ.real (S.attractorCylinder w)) ∧
          S.SpatialPrefixRatioComparison μ (1 - ε) (1 + ε) ∧
          ∃ pstar : ℝ, 0 < pstar ∧ pstar ≤ 1 ∧ ∀ (i : I) (w : List I),
            pstar ≤ μ.real (S.attractorCylinder (i :: w)) / μ.real (S.attractorCylinder w) := by
  obtain ⟨C, hC, hlim, L₀, hL₀, hRaw⟩ := exists_dimensional_near_one_spatial_prefix_comparison.{u} d hd
  refine ⟨C, hC, hlim, L₀, hL₀, ?_⟩
  intro L hL
  obtain ⟨hε0, hε1, hR⟩ := hRaw L hL
  refine ⟨hε0, hε1, ?_⟩
  intro I _ _ _ _ _ S hHom hB hLargeInto hHalf hcap
  let ε := C * (L ^ (-1 / 3 : ℝ) + L ^ (-((d - 2 : ℕ) : ℝ) / 3))
  let μ : Measure (Ambient d) := canonicalEquilibriumProbability d hd S.attractor S.attractor_compact hcap
  have hL64 : 64 < L := hL₀.trans_le hL
  have hBopen : ball (0 : Ambient d) L ⊆ S.carrier := ball_subset_closedBall.trans hB
  have hB2 : ball (0 : Ambient d) 2 ⊆ S.carrier := (ball_subset_ball (by linarith : (2 : ℝ) ≤ L)).trans hBopen
  have hInto : ∀ i, MapsTo (S.maps i) (closedBall (0 : Ambient d) 1) (closedBall 0 1) := by
    intro i x hx
    apply ball_subset_closedBall
    apply hLargeInto i
    exact ⟨x, closedBall_subset_closedBall (by linarith : (1 : ℝ) ≤ L) hx, rfl⟩
  have hpc : S.SpatialPrefixComparison μ (1 - ε) (1 + ε) := hR I S hHom hBopen hHalf hcap
  have hpos : ∀ w : List I, 0 < μ.real (S.attractorCylinder w) :=
    canonicalProbability_all_prefixes_pos d hd S hHom hB2 hHalf hInto hcap
  have hεnonneg : 0 ≤ ε := hε0
  have hεlt : ε < 1 := hε1
  refine ⟨hpos, SimilaritySystem.SpatialPrefixComparison.to_ratio S hpc (by linarith) (by linarith) hpos, ?_⟩
  obtain ⟨p, hp, hp1, hchild⟩ := uniform_child_mass_of_coarse_comparison d S μ hpc
    (by linarith : 0 < 1 - ε) (fun i => hpos [i])
  refine ⟨p, hp, hp1, ?_⟩
  intro i w
  exact (le_div_iff₀ (hpos w)).mpr (hchild i w)

end HarmonicMeasure.Heat
