module

public import AnnularExteriorSource
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section


/-! The manuscript's literal open parent annulus and its compact closure.
The closure is proved separated from the actual attractor using the true
self-similar invariance and K contained in the half-ball. -/
noncomputable section
open Filter Set MeasureTheory Metric
open HarmonicMeasure.SelfSimilar
open scoped ENNReal NNReal Topology ContDiff Laplacian
namespace HarmonicMeasure.Annular
open Potential
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]
variable (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))

def parentAnnulus : Set (Euclidean d) := ball 0 1 \ ⋃ i : I,S.maps i '' closedBall 0 1

def closedParentAnnulus : Set (Euclidean d) := closedBall 0 1 \ ⋃ i : I,S.maps i '' ball 0 1

def annularCore : Set (Euclidean d) := closure (parentAnnulus d S)

theorem maps_isOpenMap
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (i : I) : IsOpenMap (S.maps i : Euclidean d → Euclidean d) := by
  simpa [SimilaritySystem.wordMap,Dilation.coe_comp] using wordMap_isOpenMap d S hHom [i]

theorem closedParentAnnulus_compact
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y) :
    IsCompact (closedParentAnnulus d S) := by
  exact (isCompact_closedBall (0 : Euclidean d) 1).inter_right
    (isOpen_iUnion fun i => maps_isOpenMap d S hHom i (ball 0 1) isOpen_ball).isClosed_compl

theorem parentAnnulus_subset_closedParentAnnulus : parentAnnulus d S⊆closedParentAnnulus d S := by
  intro x hx
  refine ⟨ball_subset_closedBall hx.1,?_⟩
  intro hi
  obtain ⟨i,hi⟩ := mem_iUnion.mp hi
  obtain ⟨y,hy,rfl⟩ := hi
  exact hx.2 (mem_iUnion.mpr ⟨i,y,ball_subset_closedBall hy,rfl⟩)

theorem annularCore_compact_subset
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y) :
    IsCompact (annularCore d S) ∧ annularCore d S⊆closedParentAnnulus d S ∧
      annularCore d S⊆closedBall (0 : Euclidean d) 1 := by
  have hC := closedParentAnnulus_compact d S hHom
  have hsub : annularCore d S⊆closedParentAnnulus d S :=
    closure_minimal (parentAnnulus_subset_closedParentAnnulus d S) hC.isClosed
  refine ⟨hC.of_isClosed_subset isClosed_closure hsub,hsub,fun x hx => (hsub hx).1⟩

theorem closedParentAnnulus_disjoint_attractor
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2)) :
    Disjoint (closedParentAnnulus d S) S.attractor := by
  apply Set.disjoint_left.mpr
  intro x hx hxK
  have hi : x∈⋃ i : I,S.maps i '' S.attractor := by rwa [←S.attractor_invariant]
  obtain ⟨i,hi⟩ := mem_iUnion.mp hi
  obtain ⟨y,hy,hxy⟩ := hi
  have hyB : y∈ball (0 : Euclidean d) 1 := closedBall_subset_ball (by norm_num) (hHalf hy)
  exact hx.2 (mem_iUnion.mpr ⟨i,y,hyB,hxy⟩)

theorem annularCore_disjoint_attractor
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2)) :
    Disjoint (annularCore d S) S.attractor :=
  (closedParentAnnulus_disjoint_attractor d S hHalf).mono_left (annularCore_compact_subset d S hHom).2.1

end HarmonicMeasure.Annular
