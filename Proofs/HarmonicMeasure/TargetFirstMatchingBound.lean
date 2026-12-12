module

public import HarmonicMeasure.TargetFirstMatching

@[expose] public section


/-! The reverse class mismatch is bounded from actual source capacity and
strong Markov at the genuine target hitting time. A fixed source-ball witness
for every whole fine piece is selected from the proved geometry. -/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Approximation
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Heat
open MarkovProcess
variable {d n M bw J N : ℕ} {μ : Measure (GridSpace d)}
  {E G : Set (GridSpace d)} {w : ℝ}

theorem targetFirstClassFailureEvent_measure_le
    (C : PhysicalCapacityCertificate d μ E G n M bw J N w)
    (hd : 3 ≤ d) (hE : IsCompact E) (hw : 0 ≤ w)
    (hBig : 5 ≤ (2 : ℝ)^(w/capacityWeightBound d))
    (i : Fin J) (L : NNReal) (hL : (2 : NNReal) ≤ L)
    (K : Set (GridSpace d)) (hK : IsCompact K)
    (hKball : K⊆Metric.closedBall 0 (1/2 : ℝ))
    (σ : Measure (GridSpace d)) [IsProbabilityMeasure σ] :
    brownianPathLaw d σ (targetFirstClassFailureEvent C i L hL K) ≤
      ENNReal.ofReal (Real.exp (-dyadicSourceCrossingConstant d*
        ((w-14*capacityWeightBound d)/2))) := by
  have hFinite := fineSites_finite E hE.totallyBounded (extendBandSets J C.middle)
    (extendBandMesh J (physicalBandMesh n M bw))
    (extendBandMesh_ne_zero J _ (physicalBandMesh_ne_zero n M bw)) i.val
  letI : Countable (fineSites E (extendBandSets J C.middle)
      (extendBandMesh J (physicalBandMesh n M bw)) i.val) := hFinite.countable.to_subtype
  choose z hz using C.exists_middle_ball_containing_fineSitePiece i L hL K hKball
  have hFailure : brownianPathLaw d σ (fineLandingSourceFutureFailureEvent C i L hL K z) ≤
      ENNReal.ofReal (Real.exp (-dyadicSourceCrossingConstant d*
        ((w-14*capacityWeightBound d)/2))) :=
    countable_fine_landing_source_future_failure_upper C hd hE hw i K hK.isClosed z
      (C.fineSitePiece i L hL K) (fun v => (C.fineSitePiece_compact i L hL K hK v).measurableSet)
      (C.fineSitePieces_pairwise_disjoint i L hL K hKball) hz σ
  let τ := ContinuousPath.exitTimeTop Kᶜ
  have hτ : IsStoppingTime ContinuousPath.canonicalFiltration τ :=
    ContinuousPath.isStoppingTime_exitTime Kᶜ hK.isClosed.isOpen_compl
  let Z := ⋃ v,{ω | τ ω < ⊤}∩
    (fun ω => ContinuousPath.shift ((τ ω).untopD 0) ω) ⁻¹'
      {η | ContinuousPath.exitTime (Metric.ball (z v : GridSpace d)
        ((C.radii i).radius (z v) ((C.radii i).triple+2)/2)) η=⊤}
  have hZero : brownianPathLaw d σ Z=0 :=
    brownianPathLaw_countable_shifted_ball_exit_infinite_null d (by omega) σ τ hτ
      (fun v => (z v : GridSpace d))
      (fun v => (C.radii i).radius (z v) ((C.radii i).triple+2)/2)
      (fun v => div_pos ((C.radii i).radius_bounds_extended (z v) _).1 (by norm_num))
  calc
    _ ≤ brownianPathLaw d σ (fineLandingSourceFutureFailureEvent C i L hL K z∪Z) :=
      measure_mono (targetFirstClassFailureEvent_subset C hE.isClosed hBig i L hL K hKball z hz)
    _ ≤ brownianPathLaw d σ (fineLandingSourceFutureFailureEvent C i L hL K z)+
        brownianPathLaw d σ Z := measure_union_le _ _
    _ = brownianPathLaw d σ (fineLandingSourceFutureFailureEvent C i L hL K z) := by
      rw [hZero,add_zero]
    _ ≤ _ := hFailure

end HarmonicMeasure.Heat
