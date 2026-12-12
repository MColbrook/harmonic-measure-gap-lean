module

public import HarmonicMeasure.FineMatchingEvents

@[expose] public section


/-! Literal target-first matching failure is contained in the actual future
source-crossing error together with the null event of an infinite ball exit. -/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Approximation
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Heat
open MarkovProcess
variable {d n M bw J N : ℕ} {μ : Measure (GridSpace d)}
  {E G : Set (GridSpace d)} {w : ℝ}

def targetFirstClassFailureEvent
    (C : PhysicalCapacityCertificate d μ E G n M bw J N w)
    (i : Fin J) (L : NNReal) (hL : (2 : NNReal) ≤ L) (K : Set (GridSpace d)) :
    Set (ContinuousPath (GridSpace d)) :=
  {ω | ContinuousPath.exitTime Kᶜ ω < ⊤ ∧
    ω ((ContinuousPath.exitTime Kᶜ ω).toNNReal)∈C.finePieceUnion i L hL K ∧
    ContinuousPath.exitTime Kᶜ ω < ContinuousPath.exitTime Eᶜ ω} \
      fineClassMatchEvent C i L hL K

def fineLandingSourceFutureFailureEvent
    (C : PhysicalCapacityCertificate d μ E G n M bw J N w)
    (i : Fin J) (L : NNReal) (hL : (2 : NNReal) ≤ L) (K : Set (GridSpace d))
    (z : fineSites E (extendBandSets J C.middle)
      (extendBandMesh J (physicalBandMesh n M bw)) i.val → C.classes i) :
    Set (ContinuousPath (GridSpace d)) :=
  let τ := ContinuousPath.exitTimeTop Kᶜ
  let Y := fun ω : ContinuousPath (GridSpace d) => ω ((τ ω).untopD 0)
  let H := fun v => {ω : ContinuousPath (GridSpace d) | ContinuousPath.exitTime
    (Metric.ball (z v : GridSpace d) ((C.radii i).radius (z v) ((C.radii i).triple+2)/2)) ω <
      ContinuousPath.exitTime Eᶜ ω}
  ⋃ v,(Y ⁻¹' C.fineSitePiece i L hL K v∩{ω | τ ω < ⊤})∩
    (fun ω => ContinuousPath.shift ((τ ω).untopD 0) ω) ⁻¹' H v

theorem targetFirstClassFailureEvent_subset
    (C : PhysicalCapacityCertificate d μ E G n M bw J N w)
    (hE : IsClosed E) (hBig : 5 ≤ (2 : ℝ)^(w/capacityWeightBound d))
    (i : Fin J) (L : NNReal) (hL : (2 : NNReal) ≤ L)
    (K : Set (GridSpace d)) (hKball : K⊆Metric.closedBall 0 (1/2 : ℝ))
    (z : fineSites E (extendBandSets J C.middle)
      (extendBandMesh J (physicalBandMesh n M bw)) i.val → C.classes i)
    (hPiece : ∀ v,C.fineSitePiece i L hL K v⊆Metric.ball (z v : GridSpace d)
      (2*(C.radii i).radius (z v) ((C.radii i).triple+1))) :
    targetFirstClassFailureEvent C i L hL K⊆
      fineLandingSourceFutureFailureEvent C i L hL K z ∪
      ⋃ v,{ω | ContinuousPath.exitTimeTop Kᶜ ω < ⊤}∩
        (fun ω => ContinuousPath.shift ((ContinuousPath.exitTimeTop Kᶜ ω).untopD 0) ω) ⁻¹'
          {η | ContinuousPath.exitTime (Metric.ball (z v : GridSpace d)
            ((C.radii i).radius (z v) ((C.radii i).triple+2)/2)) η=⊤} := by
  intro ω hω
  obtain ⟨⟨hTK,hFine,hOrder⟩,hNotMatch⟩ := hω
  rw [C.finePieceUnion_eq_iUnion_fineSitePiece] at hFine
  obtain ⟨v,hv⟩ := mem_iUnion.mp hFine
  by_cases hFailure : ω∈fineLandingSourceFutureFailureEvent C i L hL K z
  · exact Or.inl hFailure
  · right
    by_contra hNotNull
    have hBall : ContinuousPath.exitTime (Metric.ball (z v : GridSpace d)
        ((C.radii i).radius (z v) ((C.radii i).triple+2)/2))
        (ContinuousPath.shift ((ContinuousPath.exitTime Kᶜ ω).toNNReal) ω) < ⊤ := by
      apply lt_top_iff_ne_top.mpr
      intro hInfinite
      apply hNotNull
      apply mem_iUnion.mpr
      refine ⟨v,hTK,?_⟩
      change ContinuousPath.exitTime (Metric.ball (z v : GridSpace d)
        ((C.radii i).radius (z v) ((C.radii i).triple+2)/2))
        (ContinuousPath.shift ((ContinuousPath.exitTimeTop Kᶜ ω).untopD 0) ω)=⊤
      simpa only [ContinuousPath.exitTimeTop_apply,ContinuousPath.untopD_exitTime] using hInfinite
    have hLocal : ContinuousPath.exitTime Eᶜ
        (ContinuousPath.shift ((ContinuousPath.exitTime Kᶜ ω).toNNReal) ω) ≤
      ContinuousPath.exitTime (Metric.ball (z v : GridSpace d)
        ((C.radii i).radius (z v) ((C.radii i).triple+2)/2))
        (ContinuousPath.shift ((ContinuousPath.exitTime Kᶜ ω).toNNReal) ω) := by
      by_contra hNo
      apply hFailure
      apply mem_iUnion.mpr
      refine ⟨v,⟨?_,hTK⟩,?_⟩
      · change ω ((ContinuousPath.exitTimeTop Kᶜ ω).untopD 0)∈C.fineSitePiece i L hL K v
        simpa only [ContinuousPath.exitTimeTop_apply,ContinuousPath.untopD_exitTime] using hv
      · change ContinuousPath.exitTime (Metric.ball (z v : GridSpace d)
          ((C.radii i).radius (z v) ((C.radii i).triple+2)/2))
          (ContinuousPath.shift ((ContinuousPath.exitTimeTop Kᶜ ω).untopD 0) ω) <
            ContinuousPath.exitTime Eᶜ
              (ContinuousPath.shift ((ContinuousPath.exitTimeTop Kᶜ ω).untopD 0) ω)
        simpa only [ContinuousPath.exitTimeTop_apply,ContinuousPath.untopD_exitTime] using lt_of_not_ge hNo
    have ht : (((ContinuousPath.exitTime Kᶜ ω).toNNReal : NNReal) : ENNReal) ≤
        ContinuousPath.exitTime Eᶜ ω := by
      simpa only [ENNReal.coe_toNNReal hTK.ne] using hOrder.le
    have hSuccess := C.successful_source_hit_matches_fine_centre hE hBig i (z v)
      L hL K hKball v (hPiece v) ω _ ht hv hLocal hBall
    exact hNotMatch ⟨hSuccess.1,hTK,v,hv,hSuccess.2⟩

end HarmonicMeasure.Heat
