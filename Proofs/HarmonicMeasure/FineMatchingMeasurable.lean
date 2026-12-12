module

public import HarmonicMeasure.FineMatchingEvents

@[expose] public section


/-! Measurability of the literal finite-hit positions and fine matching event,
including its distance constraint and countable existential piece index. -/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Approximation
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Heat
open MarkovProcess

theorem measurable_firstHitPosition (d : ℕ) (K : Set (GridSpace d)) (hK : IsClosed K) :
    Measurable (fun ω : ContinuousPath (GridSpace d) =>
      ω ((ContinuousPath.exitTime Kᶜ ω).toNNReal)) := by
  have hτ : IsStoppingTime ContinuousPath.canonicalFiltration (ContinuousPath.exitTimeTop Kᶜ) :=
    ContinuousPath.isStoppingTime_exitTime Kᶜ hK.isOpen_compl
  simpa only [ContinuousPath.exitTimeTop_apply,ContinuousPath.untopD_exitTime] using
    ContinuousPath.measurable_eval_untopD_stoppingTime (ContinuousPath.exitTimeTop Kᶜ) hτ

theorem measurableSet_fineClassMatchEvent
    {d n M bw J N : ℕ} {μ : Measure (GridSpace d)}
    {E G : Set (GridSpace d)} {w : ℝ}
    (C : PhysicalCapacityCertificate d μ E G n M bw J N w)
    (hE : IsCompact E) (i : Fin J) (L : NNReal) (hL : (2 : NNReal) ≤ L)
    (K : Set (GridSpace d)) (hK : IsCompact K) :
    MeasurableSet (fineClassMatchEvent C i L hL K) := by
  have hFinite := fineSites_finite E hE.totallyBounded (extendBandSets J C.middle)
    (extendBandMesh J (physicalBandMesh n M bw))
    (extendBandMesh_ne_zero J _ (physicalBandMesh_ne_zero n M bw)) i.val
  letI : Countable (fineSites E (extendBandSets J C.middle)
      (extendBandMesh J (physicalBandMesh n M bw)) i.val) := hFinite.countable.to_subtype
  have hYE := measurable_firstHitPosition d E hE.isClosed
  have hYK := measurable_firstHitPosition d K hK.isClosed
  have hEq : fineClassMatchEvent C i L hL K={ω | ContinuousPath.exitTime Eᶜ ω < ⊤}∩
    ({ω | ContinuousPath.exitTime Kᶜ ω < ⊤}∩
      ⋃ v, {ω | ω ((ContinuousPath.exitTime Kᶜ ω).toNNReal)∈C.fineSitePiece i L hL K v}∩
        {ω | dist (ω ((ContinuousPath.exitTime Eᶜ ω).toNNReal)) (v : GridSpace d) ≤
          3*physicalBandLargeRadius n bw i}) := by
    ext ω
    simp only [fineClassMatchEvent,mem_inter_iff,mem_iUnion,mem_ofPred_eq]
  rw [hEq]
  refine (measurableSet_lt (ContinuousPath.measurable_exitTime Eᶜ hE.isClosed.isOpen_compl)
    measurable_const).inter ((measurableSet_lt
      (ContinuousPath.measurable_exitTime Kᶜ hK.isClosed.isOpen_compl) measurable_const).inter ?_)
  apply MeasurableSet.iUnion
  intro v
  exact ((C.fineSitePiece_compact i L hL K hK v).measurableSet.preimage hYK).inter
    (measurableSet_le (hYE.dist measurable_const) measurable_const)

end HarmonicMeasure.Heat
