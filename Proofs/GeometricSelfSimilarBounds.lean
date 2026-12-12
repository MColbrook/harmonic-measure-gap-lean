module

public import SelfSimilarRelaxationBound
public import HarmonicMeasure.CarrierExtension

@[expose] public section


/-! Literal separated-ball geometry suffices for the actual canonical bound.
The auxiliary coding carrier is reconstructed as the closed radius-two ball;
all maps and the actual attractor are preserved by coding uniqueness. Thus
no carrier-size condition narrows the geometric class in the manuscript.
Reuse: the actual coding-tail identity and carrier-extension word-map lemma,
authored in this project's independently reviewed symbolic development. -/
noncomputable section
set_option autoImplicit false
open Set Function Metric MeasureTheory
open scoped NNReal ENNReal Topology
namespace HarmonicMeasure.SelfSimilar.SimilaritySystem
variable {I X : Type*} [Fintype I] [MetricSpace X] [Nontrivial X] [CompleteSpace X]

theorem coding_eq_of_attractor_subset_carrier (S T : SimilaritySystem I X)
    (hMaps : S.maps=T.maps) (hK : S.attractor⊆T.carrier) (code : ℕ → I) :
    S.coding code=T.coding code := by
  apply T.coding_unique code
  intro n
  refine ⟨S.coding (codeTail n code),hK ⟨codeTail n code,rfl⟩,?_⟩
  rw [←wordMap_eq_of_maps_eq S T hMaps (PiNat.res code n)]
  exact (S.coding_eq_wordMap_tail code n).symm

theorem attractor_eq_of_attractor_subset_carrier (S T : SimilaritySystem I X)
    (hMaps : S.maps=T.maps) (hK : S.attractor⊆T.carrier) : S.attractor=T.attractor := by
  have hCodes : S.coding=T.coding := funext (coding_eq_of_attractor_subset_carrier S T hMaps hK)
  change Set.range S.coding=Set.range T.coding
  exact congrArg Set.range hCodes

end HarmonicMeasure.SelfSimilar.SimilaritySystem
namespace HarmonicMeasure.Paper
open HarmonicMeasure.Potential HarmonicMeasure.SelfSimilar
variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]
variable {d : ℕ} [NeZero d]

def geometricBallCarrierTwo (S : SimilaritySystem I (Euclidean d))
    (hInto : ∀ i,S.maps i '' closedBall (0 : Euclidean d) 2⊆ball 0 1)
    (hSep : Pairwise (fun i j => Disjoint
      (S.maps i '' closedBall (0 : Euclidean d) 2)
      (S.maps j '' closedBall (0 : Euclidean d) 2))) :
    SimilaritySystem I (Euclidean d) where
  maps := S.maps
  carrier := closedBall 0 2
  compact := isCompact_closedBall _ _
  nonempty := ⟨0,by simp⟩
  into i x hx := (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (show (1 : ℝ)≤2 by norm_num))) (hInto i ⟨x,hx,rfl⟩)
  contracting := S.contracting
  separated := hSep

theorem geometricBallCarrierTwo_coding (S : SimilaritySystem I (Euclidean d))
    (hInto : ∀ i,S.maps i '' closedBall (0 : Euclidean d) 2⊆ball 0 1)
    (hSep : Pairwise (fun i j => Disjoint
      (S.maps i '' closedBall (0 : Euclidean d) 2)
      (S.maps j '' closedBall (0 : Euclidean d) 2)))
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2)) (code : ℕ → I) :
    (geometricBallCarrierTwo S hInto hSep).coding code=S.coding code := by
  symm
  exact SimilaritySystem.coding_eq_of_attractor_subset_carrier S
    (geometricBallCarrierTwo S hInto hSep) rfl
    (hHalf.trans (closedBall_subset_closedBall (by norm_num))) code

theorem geometricBallCarrierTwo_attractor (S : SimilaritySystem I (Euclidean d))
    (hInto : ∀ i,S.maps i '' closedBall (0 : Euclidean d) 2⊆ball 0 1)
    (hSep : Pairwise (fun i j => Disjoint
      (S.maps i '' closedBall (0 : Euclidean d) 2)
      (S.maps j '' closedBall (0 : Euclidean d) 2)))
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2)) :
    (geometricBallCarrierTwo S hInto hSep).attractor=S.attractor := by
  change Set.range (geometricBallCarrierTwo S hInto hSep).coding=Set.range S.coding
  exact congrArg Set.range (funext (geometricBallCarrierTwo_coding S hInto hSep hHalf))

theorem canonical_geometric_selfSimilar_relaxation_bound
    (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d)) (hd : 3≤d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ)•y)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (hInto : ∀ i,S.maps i '' closedBall (0 : Euclidean d) 2⊆ball 0 1)
    (hSep : Pairwise (fun i j => Disjoint
      (S.maps i '' closedBall (0 : Euclidean d) 2)
      (S.maps j '' closedBall (0 : Euclidean d) 2)))
    (hcap : newtonianCapacityOn d S.attractor≠0) :
    (upperHausdorffDim (canonicalEquilibriumProbability d hd S.attractor S.attractor_compact hcap :
      Measure (Euclidean d))).toReal≤(d : ℝ)-1+HarmonicMeasure.Relaxation.value (d-1) := by
  let T := geometricBallCarrierTwo S hInto hSep
  have hKT : T.attractor=S.attractor := geometricBallCarrierTwo_attractor S hInto hSep hHalf
  have hcapT : newtonianCapacityOn d T.attractor≠0 := by rwa [hKT]
  have hHalfT : T.attractor⊆closedBall (0 : Euclidean d) (1/2) := by rwa [hKT]
  have h := canonical_selfSimilar_relaxation_bound d T hd hHom
    (show ball (0 : Euclidean d) 2⊆T.carrier from ball_subset_closedBall) hHalfT hInto hcapT
  simpa only [hKT] using h

theorem exists_canonical_geometric_selfSimilar_exact_dimension
    (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d)) (hd : 3≤d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ)•y)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (hInto : ∀ i,S.maps i '' closedBall (0 : Euclidean d) 2⊆ball 0 1)
    (hSep : Pairwise (fun i j => Disjoint
      (S.maps i '' closedBall (0 : Euclidean d) 2)
      (S.maps j '' closedBall (0 : Euclidean d) 2)))
    (hcap : newtonianCapacityOn d S.attractor≠0) :
    ∃ s : NNReal,IsExactDimensional
      (canonicalEquilibriumProbability d hd S.attractor S.attractor_compact hcap : Measure (Euclidean d)) s ∧
      upperHausdorffDim
        (canonicalEquilibriumProbability d hd S.attractor S.attractor_compact hcap : Measure (Euclidean d))=
          (s : ENNReal) := by
  let T := geometricBallCarrierTwo S hInto hSep
  have hKT : T.attractor=S.attractor := geometricBallCarrierTwo_attractor S hInto hSep hHalf
  have hcapT : newtonianCapacityOn d T.attractor≠0 := by rwa [hKT]
  have hHalfT : T.attractor⊆closedBall (0 : Euclidean d) (1/2) := by rwa [hKT]
  obtain ⟨s,hExact,hDim⟩ := exists_canonical_selfSimilar_exact_dimension d T hd hHom
    (show ball (0 : Euclidean d) 2⊆T.carrier from ball_subset_closedBall) hHalfT hcapT
  exact ⟨s,by simpa only [hKT] using hExact,by simpa only [hKT] using hDim⟩

end HarmonicMeasure.Paper
