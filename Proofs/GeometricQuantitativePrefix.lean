module

public import GeometricSelfSimilarBounds
public import MeshUniformPrefix
public import CanonicalQuantitativePrefix

@[expose] public section


/-! Full geometric quantitative prefix lemma, without a condition on an
arbitrary auxiliary coding carrier. Literal enlarged CLOSED ball images give
a genuine closed-L carrier. Actual coding uniqueness preserves the physical
maps, attractor and every cylinder; the canonical probability is identical.
All dimension-only constants retain the accepted quantitative rate and order
of quantifiers, and both Borel quotient bounds and positive child ratios.
The manuscript's Section4 unit-ball normalization is used here. -/
noncomputable section
set_option autoImplicit false
universe u
open Set Function Metric MeasureTheory Filter
open HarmonicMeasure.Potential HarmonicMeasure.SelfSimilar HarmonicMeasure.Reduction
open scoped NNReal ENNReal Topology
namespace HarmonicMeasure.Paper
variable {d : ℕ} [NeZero d] {I : Type u} [Fintype I]

def geometricLargeBallCarrier (S : SimilaritySystem I (Euclidean d)) (L : ℝ) (hL : 1 ≤ L)
    (hInto : ∀ i,S.maps i '' closedBall (0 : Euclidean d) L ⊆ ball 0 1)
    (hSep : Pairwise (fun i j => Disjoint
      (S.maps i '' closedBall (0 : Euclidean d) L)
      (S.maps j '' closedBall (0 : Euclidean d) L))) : SimilaritySystem I (Euclidean d) where
  maps := S.maps
  carrier := closedBall 0 L
  compact := isCompact_closedBall _ _
  nonempty := ⟨0,by simp only [mem_closedBall,dist_self];linarith⟩
  into i x hx := (ball_subset_closedBall.trans (closedBall_subset_closedBall hL)) (hInto i ⟨x,hx,rfl⟩)
  contracting := S.contracting
  separated := hSep

theorem geometricLargeBallCarrier_attractor (S : SimilaritySystem I (Euclidean d))
    (L : ℝ) (hL : 1 ≤ L)
    (hInto : ∀ i,S.maps i '' closedBall (0 : Euclidean d) L ⊆ ball 0 1)
    (hSep : Pairwise (fun i j => Disjoint
      (S.maps i '' closedBall (0 : Euclidean d) L)
      (S.maps j '' closedBall (0 : Euclidean d) L)))
    (hHalf : S.attractor ⊆ closedBall (0 : Euclidean d) (1/2)) :
    (geometricLargeBallCarrier S L hL hInto hSep).attractor=S.attractor := by
  symm
  exact SimilaritySystem.attractor_eq_of_attractor_subset_carrier S
    (geometricLargeBallCarrier S L hL hInto hSep) rfl
    (hHalf.trans (closedBall_subset_closedBall (by linarith)))

end HarmonicMeasure.Paper
namespace HarmonicMeasure.Heat
open HarmonicMeasure.Paper
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

theorem exists_geometric_quantitative_prefix_comparison (d : ℕ) [NeZero d] (hd : 3 ≤ d) :
    ∃ C : ℝ,1 ≤ C ∧
      Tendsto (fun L : ℝ => C*(L^(-1/3 : ℝ)+L^(-((d-2 : ℕ) : ℝ)/3))) atTop (𝓝 0) ∧
      ∃ L₀ : ℝ,64 < L₀ ∧ ∀ L : ℝ,L₀ ≤ L →
        let ε := C*(L^(-1/3 : ℝ)+L^(-((d-2 : ℕ) : ℝ)/3))
        0 ≤ ε ∧ ε < 1 ∧
        ∀ (I : Type u) [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
          [MeasurableSpace I] [BorelSpace I],
        ∀ (S : SimilaritySystem I (Ambient d)),
        (∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y) →
        (∀ i,S.maps i '' closedBall (0 : Ambient d) L ⊆ ball 0 1) →
        Pairwise (fun i j => Disjoint (S.maps i '' closedBall (0 : Ambient d) L)
          (S.maps j '' closedBall (0 : Ambient d) L)) →
        S.attractor ⊆ closedBall (0 : Ambient d) (1/2) →
        ∀ hcap : newtonianCapacityOn d S.attractor ≠ 0,
          let μ : Measure (Ambient d) := canonicalEquilibriumProbability d hd S.attractor S.attractor_compact hcap
          (∀ w : List I,0 < μ.real (S.attractorCylinder w)) ∧
          S.SpatialPrefixRatioComparison μ (1-ε) (1+ε) ∧
          ∃ pstar : ℝ,0 < pstar ∧ pstar ≤ 1 ∧ ∀ (i : I) (w : List I),
            pstar ≤ μ.real (S.attractorCylinder (i::w))/μ.real (S.attractorCylinder w) := by
  obtain ⟨C,hC,hLimit,L₀,hL₀,hRaw⟩ := exists_dimensional_quantitative_prefix_comparison.{u} d hd
  refine ⟨C,hC,hLimit,L₀,hL₀,?_⟩
  intro L hL
  obtain ⟨hε0,hε1,hData⟩ := hRaw L hL
  refine ⟨hε0,hε1,?_⟩
  intro I _ _ _ _ _ S hHom hInto hSep hHalf hcap
  have hL1 : 1 ≤ L := by linarith
  let T := geometricLargeBallCarrier S L hL1 hInto hSep
  have hKT : T.attractor=S.attractor := geometricLargeBallCarrier_attractor S L hL1 hInto hSep hHalf
  have hcapT : newtonianCapacityOn d T.attractor ≠ 0 := by rwa [hKT]
  have hHalfT : T.attractor ⊆ closedBall (0 : Ambient d) (1/2) := by rwa [hKT]
  let ε := C*(L^(-1/3 : ℝ)+L^(-((d-2 : ℕ) : ℝ)/3))
  let μ : Measure (Ambient d) := canonicalEquilibriumProbability d hd S.attractor S.attractor_compact hcap
  let μT : Measure (Ambient d) := canonicalEquilibriumProbability d hd T.attractor T.attractor_compact hcapT
  have hMu : μT=μ := by simp only [μT,μ,hKT]
  obtain ⟨hPosT,hRatioT,p,hp,hp1,hChildT⟩ :=
    hData I T hHom (show closedBall (0 : Ambient d) L ⊆ T.carrier from Subset.rfl) hInto hHalfT hcapT
  change (∀ w : List I,0 < μT.real (T.attractorCylinder w)) at hPosT
  change T.SpatialPrefixRatioComparison μT (1-ε) (1+ε) at hRatioT
  change ∀ (i : I) (w : List I),p ≤ μT.real (T.attractorCylinder (i::w))/μT.real (T.attractorCylinder w) at hChildT
  rw [hMu] at hPosT hRatioT hChildT
  have hCylinder (w : List I) : T.attractorCylinder w=S.attractorCylinder w := by
    change T.wordMap w '' T.attractor=S.wordMap w '' S.attractor
    rw [hKT,SimilaritySystem.wordMap_eq_of_maps_eq T S rfl w]
  have hPos : ∀ w : List I,0 < μ.real (S.attractorCylinder w) := by
    intro w
    simpa only [hCylinder] using hPosT w
  have hεnonneg : 0 ≤ ε := hε0
  have hεlt : ε < 1 := hε1
  have hNonneg : 0 ≤ 1-ε := sub_nonneg.mpr hεlt.le
  have hPositive : 0 ≤ 1+ε := add_nonneg zero_le_one hεnonneg
  have hMassT := SimilaritySystem.SpatialPrefixRatioComparison.to_mass T hRatioT hNonneg hPositive
  have hMassS := SimilaritySystem.SpatialPrefixComparison.of_maps_attractor_eq T S rfl hKT hMassT
  refine ⟨hPos,SimilaritySystem.SpatialPrefixComparison.to_ratio S hMassS hNonneg hPositive hPos,
    p,hp,hp1,?_⟩
  intro i w
  simpa only [hCylinder] using hChildT i w

end HarmonicMeasure.Heat
