module

public import CanonicalNearOnePrefix
public import MeshCarrierRadius
public import Mathlib.Tactic.GCongr

@[expose] public section


/-!
A uniform prefix estimate for the mesh approximation. An invariant ball of radius `L/4` and monotonicity of the constants give the factors `1/2` and `3/2` uniformly in the alphabet and mesh.
-/
noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory Filter
open HarmonicMeasure.Potential HarmonicMeasure.SelfSimilar
open scoped NNReal ENNReal Topology
universe u
namespace HarmonicMeasure.SelfSimilar.SimilaritySystem
variable {I X : Type*} [Fintype I] [MetricSpace X] [Nontrivial X] [CompleteSpace X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [TopologicalSpace I] [DiscreteTopology I] [MeasurableSpace I] [BorelSpace I]

theorem SpatialPrefixComparison.of_maps_attractor_eq
    (S T : SimilaritySystem I X) (hMaps : S.maps=T.maps) (hAttr : S.attractor=T.attractor)
    {μ : Measure X} {a b : ℝ} (h : S.SpatialPrefixComparison μ a b) :
    T.SpatialPrefixComparison μ a b := by
  have hW (w : List I) : S.wordMap w=T.wordMap w := wordMap_eq_of_maps_eq S T hMaps w
  have hC (w : List I) : S.attractorCylinder w=T.attractorCylinder w := by
    simp only [attractorCylinder,hW w,hAttr]
  constructor
  · intro w A hA hAT
    have hAS : A⊆S.attractor := by rwa [hAttr]
    simpa only [hW w,hC w] using h.lower w A hA hAS
  · intro w A hA hAT
    have hAS : A⊆S.attractor := by rwa [hAttr]
    simpa only [hW w,hC w] using h.upper w A hA hAS

theorem SpatialPrefixComparison.weaken (S : SimilaritySystem I X)
    {μ : Measure X} {a b a' b' : ℝ} (h : S.SpatialPrefixComparison μ a b)
    (ha : a'≤a) (hb : b≤b') : S.SpatialPrefixComparison μ a' b' := by
  constructor
  · intro w A hA hAK
    calc
      ENNReal.ofReal a'*μ (S.attractorCylinder w)*μ A≤
          ENNReal.ofReal a*μ (S.attractorCylinder w)*μ A := by gcongr
      _≤μ (S.wordMap w '' A) := h.lower w A hA hAK
  · intro w A hA hAK
    calc
      μ (S.wordMap w '' A)≤ENNReal.ofReal b*μ (S.attractorCylinder w)*μ A := h.upper w A hA hAK
      _≤ENNReal.ofReal b'*μ (S.attractorCylinder w)*μ A := by gcongr
end HarmonicMeasure.SelfSimilar.SimilaritySystem

namespace HarmonicMeasure.Approximation
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

theorem exists_mesh_canonical_uniform_prefix_comparison (d : ℕ) [NeZero d] (hd : 3≤d) :
    ∃T : ℝ,4≤T ∧ ∀(L : NNReal),T≤(L : ℝ) →
      ∀(I : Type u) [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
        [MeasurableSpace I] [BorelSpace I],
      ∀(z : I→Euclidean d) (m : I→NNReal) (hm : ∀i,m i≠0) (hsmall : ∀i,m i≤1)
        (hz : ∀i,‖z i‖≤(1/4 : ℝ))
        (hsep : ∀i j,i≠j → max (m i : ℝ) (m j : ℝ)<dist (z i) (z j))
        (hL : (4 : NNReal)≤L)
        (hcap : newtonianCapacityOn d (meshAffineSystem z m hm hsmall hz hsep L hL).attractor≠0),
      (meshAffineSystem z m hm hsmall hz hsep L hL).SpatialPrefixComparison
        (canonicalEquilibriumProbability d hd (meshAffineSystem z m hm hsmall hz hsep L hL).attractor
          (meshAffineSystem z m hm hsmall hz hsep L hL).attractor_compact hcap : Measure (Euclidean d))
        (1/2) (3/2) := by
  obtain ⟨C,hC,hlim,L0,hL0,hRaw⟩ := Heat.exists_dimensional_near_one_spatial_prefix_comparison.{u} d hd
  have hSmall : ∀ᶠ R : ℝ in atTop,C*(R^(-1/3 : ℝ)+R^(-((d-2 : ℕ) : ℝ)/3))<1/2 :=
    hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ)<1/2))
  obtain ⟨U,hU⟩ := eventually_atTop.mp hSmall
  refine ⟨max 4 (4*max L0 U),le_max_left _ _,?_⟩
  intro L hLT I _ _ _ _ _ z m hm hsmall hz hsep hL hcap
  let R : ℝ := (L : ℝ)/4
  have hLreal : (4 : ℝ)≤L := by exact_mod_cast hL
  have hR : 1≤R := by dsimp only [R];linarith
  have hScale : 2*R≤(L : ℝ) := by dsimp only [R];linarith [L.coe_nonneg]
  have hBand : 4*max L0 U≤(L : ℝ) := (le_max_right _ _).trans hLT
  have hR0 : L0≤R := by dsimp only [R];linarith [le_max_left L0 U]
  have hRU : U≤R := by dsimp only [R];linarith [le_max_right L0 U]
  obtain ⟨hε0,hε1,hFamily⟩ := hRaw R hR0
  let ε : ℝ := C*(R^(-1/3 : ℝ)+R^(-((d-2 : ℕ) : ℝ)/3))
  have hεsmall : ε<1/2 := hU R hRU
  let S := meshSystemCarrierRadius z m hm hsmall hz hsep L hL R hR hScale
  let S0 := meshAffineSystem z m hm hsmall hz hsep L hL
  have hHom : ∀i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ)•y := by
    intro i y
    simp only [S,meshSystemCarrierRadius_maps_formula,meshSystemCarrierRadius_ratio,smul_zero,add_zero]
  have hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2) :=
    (meshSystemCarrierRadius_attractor_halfBall z m hm hsmall hz hsep L hL R hR hScale).trans ball_subset_closedBall
  have hcapS : newtonianCapacityOn d S.attractor≠0 := by
    simpa only [S,meshSystemCarrierRadius_attractor] using hcap
  have hP := hFamily I S hHom
    (meshSystemCarrierRadius_contains_ball z m hm hsmall hz hsep L hL R hR hScale) hHalf hcapS
  let μ : Measure (Euclidean d) := canonicalEquilibriumProbability d hd S0.attractor S0.attractor_compact hcap
  have hP' : S.SpatialPrefixComparison μ (1-ε) (1+ε) := by
    simpa only [S,S0,meshSystemCarrierRadius_attractor] using hP
  have hWeak : S.SpatialPrefixComparison μ (1/2) (3/2) :=
    SimilaritySystem.SpatialPrefixComparison.weaken S hP' (by linarith) (by linarith)
  exact SimilaritySystem.SpatialPrefixComparison.of_maps_attractor_eq S S0 rfl
    (meshSystemCarrierRadius_attractor z m hm hsmall hz hsep L hL R hR hScale) hWeak

end HarmonicMeasure.Approximation
