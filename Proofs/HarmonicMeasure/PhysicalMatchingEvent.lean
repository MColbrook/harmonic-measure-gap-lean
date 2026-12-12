module

public import HarmonicMeasure.SourceFirstMatching
public import HarmonicMeasure.TargetFirstMatching
public import HarmonicMeasure.CoarseHitControl

@[expose] public section


/-! The literal one-event physical match, with centre constant three. All
first-hit orders, including equal finite hitting times, are retained. The
following deterministic decomposition does not assume a stochastic estimate. -/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Approximation
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Heat
open MarkovProcess
variable {d n M bw J N : ℕ} {μ : Measure (GridSpace d)}
  {E G : Set (GridSpace d)} {w : ℝ}

def physicalMatchingEvent
    (C : PhysicalCapacityCertificate d μ E G n M bw J N w)
    (F : Set (GridSpace d)) (L : NNReal) (hL : (2 : NNReal) ≤ L)
    (K : Set (GridSpace d)) : Set (ContinuousPath (GridSpace d)) :=
  brownianHitEvent d Eᶜ (bufferTrim J F C.inner C.outer)∩
    ⋃ i : Fin J,fineClassMatchEvent C i L hL K

theorem physicalMatchingEvent_subset_source
    (C : PhysicalCapacityCertificate d μ E G n M bw J N w)
    (F : Set (GridSpace d)) (L : NNReal) (hL : (2 : NNReal) ≤ L)
    (K : Set (GridSpace d)) :
    physicalMatchingEvent C F L hL K⊆brownianHitEvent d Eᶜ F := by
  intro ω hω
  exact ⟨hω.1.1,hω.1.2.1.1⟩

theorem physicalMatchingEvent_subset_fine
    (C : PhysicalCapacityCertificate d μ E G n M bw J N w)
    (F : Set (GridSpace d)) (L : NNReal) (hL : (2 : NNReal) ≤ L)
    (K : Set (GridSpace d)) :
    physicalMatchingEvent C F L hL K⊆
      brownianHitEvent d Kᶜ (⋃ i : Fin J,C.finePieceUnion i L hL K) := by
  intro ω hω
  obtain ⟨i,hi⟩ := mem_iUnion.mp hω.2
  obtain ⟨v,hv,_hDist⟩ := hi.2.2
  refine ⟨hi.2.1,mem_iUnion.mpr ⟨i,?_⟩⟩
  rw [C.finePieceUnion_eq_iUnion_fineSitePiece]
  exact mem_iUnion.mpr ⟨v,hv⟩

theorem physicalMatchingEvent_source_failure_subset
    (C : PhysicalCapacityCertificate d μ E G n M bw J N w)
    (F Coarse : Set (GridSpace d)) (L : NNReal) (hL : (2 : NNReal) ≤ L)
    (K : Set (GridSpace d)) (hK : IsClosed K)
    (hCover : K⊆(⋃ i : Fin J,C.finePieceUnion i L hL K)∪Coarse) :
    brownianHitEvent d Eᶜ F\physicalMatchingEvent C F L hL K⊆
      brownianHitEvent d Eᶜ (F\bufferTrim J F C.inner C.outer)∪
      (coarseLandingBeforeSourceEvent d E F K Coarse∪
        ((⋃ i : Fin J,sourceFirstClassFailureEvent C F i L hL K)∪
          ⋃ i : Fin J,targetFirstClassFailureEvent C i L hL K)) := by
  intro ω hω
  obtain ⟨hSource,hNotMatch⟩ := hω
  change ContinuousPath.exitTime Eᶜ ω < ⊤ ∧
    ω ((ContinuousPath.exitTime Eᶜ ω).toNNReal)∈F at hSource
  by_cases hFn : ω ((ContinuousPath.exitTime Eᶜ ω).toNNReal)∈bufferTrim J F C.inner C.outer
  · right
    by_cases hOrder : ContinuousPath.exitTime Eᶜ ω ≤ ContinuousPath.exitTime Kᶜ ω
    · right;left
      have hClasses := leastCoverClass_union J (bufferTrim J F C.inner C.outer) C.inner
        (fun _ hx => hx.1.2)
      have hIn := hFn
      rw [←hClasses] at hIn
      obtain ⟨i,hi⟩ := mem_iUnion.mp hIn
      apply mem_iUnion.mpr
      refine ⟨i,⟨hSource.1,hi,hOrder⟩,?_⟩
      intro hMatch
      exact hNotMatch ⟨⟨hSource.1,hFn⟩,mem_iUnion.mpr ⟨i,hMatch⟩⟩
    · have hStrict := lt_of_not_ge hOrder
      have hTK : ContinuousPath.exitTime Kᶜ ω < ⊤ := hStrict.trans hSource.1
      have hLand := coordinate_hit_closed_of_finite K hK ω hTK.ne
      rcases hCover hLand with hFine | hCoarse
      · right;right
        obtain ⟨i,hi⟩ := mem_iUnion.mp hFine
        apply mem_iUnion.mpr
        refine ⟨i,⟨hTK,hi,hStrict⟩,?_⟩
        intro hMatch
        exact hNotMatch ⟨⟨hSource.1,hFn⟩,mem_iUnion.mpr ⟨i,hMatch⟩⟩
      · left
        exact ⟨hSource,hStrict.le,hTK,hCoarse⟩
  · exact Or.inl ⟨hSource.1,hSource.2,hFn⟩

end HarmonicMeasure.Heat
