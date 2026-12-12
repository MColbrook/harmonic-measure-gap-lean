module

public import HarmonicMeasure.PhysicalMatchingMeasurable
public import HarmonicMeasure.SphereHitMasses
public import HarmonicMeasure.SelfSimilarCylinders

@[expose] public section


/-! Genuine finite first-hit-piece partition of an actual self-similar
attractor. Infinite hit times are excluded explicitly and finite hits at time
zero are included. No random index or partition property is assumed. -/
noncomputable section
open Filter Set Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Potential HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Heat
open MarkovProcess
variable {d : ℕ} [NeZero d] {I : Type*} [Fintype I]
  [TopologicalSpace I] [DiscreteTopology I]

def selfSimilarFirstPieceEvent (S : SelfSimilar.SimilaritySystem I (Ambient d))
    (i : I) : Set (ContinuousPath (Ambient d)) :=
  brownianHitEvent d S.attractorᶜ (S.maps i '' S.attractor)

theorem selfSimilarFirstPiece_compact (S : SelfSimilar.SimilaritySystem I (Ambient d)) (i : I) :
    IsCompact (S.maps i '' S.attractor) :=
  S.attractor_compact.image (Dilation.lipschitzWith (f := S.maps i)).continuous

theorem measurableSet_selfSimilarFirstPieceEvent
    (S : SelfSimilar.SimilaritySystem I (Ambient d)) (i : I) :
    MeasurableSet (selfSimilarFirstPieceEvent S i) :=
  measurableSet_brownianHitEvent d S.attractorᶜ S.attractor_compact.isClosed.isOpen_compl
    _ (selfSimilarFirstPiece_compact S i).measurableSet

theorem selfSimilarFirstPieceEvents_pairwise_disjoint
    (S : SelfSimilar.SimilaritySystem I (Ambient d)) :
    Pairwise (Disjoint on (selfSimilarFirstPieceEvent S)) := by
  have hCarrier : S.attractor⊆S.carrier := by
    rintro x ⟨a,rfl⟩
    exact S.coding_mem_carrier a
  intro i j hij
  apply Set.disjoint_left.mpr
  intro ω hωi hωj
  exact Set.disjoint_left.mp (S.separated hij)
    (image_mono hCarrier hωi.2) (image_mono hCarrier hωj.2)

theorem selfSimilarFirstPieceEvents_union
    (S : SelfSimilar.SimilaritySystem I (Ambient d)) :
    (⋃ i : I,selfSimilarFirstPieceEvent S i)=
      {ω | ContinuousPath.exitTime S.attractorᶜ ω < ⊤} := by
  ext ω
  constructor
  · intro hω
    obtain ⟨i,hi⟩ := mem_iUnion.mp hω
    exact hi.1
  · intro hT
    have hLand := Approximation.coordinate_hit_closed_of_finite S.attractor
      S.attractor_compact.isClosed ω hT.ne
    have hIn : ω ((ContinuousPath.exitTime S.attractorᶜ ω).toNNReal)∈
        ⋃ i : I,S.maps i '' S.attractor := by
      rw [←S.attractor_invariant]
      exact hLand
    obtain ⟨i,hi⟩ := mem_iUnion.mp hIn
    apply mem_iUnion.mpr
    refine ⟨i,hT,?_⟩
    simpa only [ContinuousPath.exitTimeTop_apply,ContinuousPath.untopD_exitTime] using hi

end HarmonicMeasure.Heat
