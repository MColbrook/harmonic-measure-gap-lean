module

public import HarmonicMeasure.FinePieceGeometry
public import HarmonicMeasure.CountableStoppedUpper
public import HarmonicMeasure.CertifiedBallSelection

@[expose] public section


/-! Actual fine-band survival after a source hit, summed over a countable
Borel subordinate ball partition. The common probability bound is derived
from the certified capacity estimate and genuine strong Markov property. -/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Approximation
open scoped ENNReal NNReal Topology BigOperators Classical
namespace HarmonicMeasure.Heat
open MarkovProcess

theorem countable_fine_class_future_failure_upper
    {d n M bw J N : ℕ} {μ : Measure (GridSpace d)}
    {E G : Set (GridSpace d)} {w : ℝ}
    (C : PhysicalCapacityCertificate d μ E G n M bw J N w)
    (hd : 3 ≤ d) (hE : IsCompact E) (hDw : capacityWeightBound d ≤ w)
    (hBig : 5 ≤ (2 : ℝ)^(w/capacityWeightBound d))
    (F : Set (GridSpace d)) (hF : MeasurableSet F) (i : Fin J)
    {I : Type*} [Countable I] (z : I → C.classes i)
    (A : I → Set (GridSpace d)) (hA : ∀ j,MeasurableSet (A j))
    (hDis : Pairwise (Disjoint on A))
    (hBall : ∀ j,A j⊆Metric.ball (z j : GridSpace d)
      ((C.radii i).radius (z j) (C.radii i).triple))
    (L : NNReal) (hL : (2 : NNReal) ≤ L)
    (K : Set (GridSpace d)) (hK : IsCompact K)
    (hKball : K⊆Metric.closedBall 0 (1/2 : ℝ))
    (β : ProbabilityMeasure (GridSpace d)) (hβK : (β : Measure (GridSpace d)) Kᶜ=0)
    (B : NNReal) (hβE : rieszEnergy (d-2) (β : Measure (GridSpace d)) ≤ (B : ENNReal))
    (σ : Measure (GridSpace d)) [IsProbabilityMeasure σ] :
    let τ := ContinuousPath.exitTimeTop Eᶜ
    let Y := fun ω : ContinuousPath (GridSpace d) => ω ((τ ω).untopD 0)
    let D := leastCoverClass J (bufferTrim J F C.inner C.outer) C.inner i
    let Past := fun j => Y ⁻¹' (D∩A j)
    let H := fun j => {ω : ContinuousPath (GridSpace d) | ContinuousPath.exitTime
      (Metric.ball (z j : GridSpace d) ((C.radii i).radius (z j) ((C.radii i).triple+1)/2)) ω <
      ContinuousPath.exitTime (C.finePieceUnion i L hL K)ᶜ ω}
    brownianPathLaw d σ (⋃ j,(Past j∩{ω | τ ω < ⊤})∩
      (fun ω => ContinuousPath.shift ((τ ω).untopD 0) ω) ⁻¹' H j) ≤
      ENNReal.ofReal (Real.exp (-(dyadicPieceCrossingConstant d B/(L : ℝ)^(d-2))*
        ((w-12*capacityWeightBound d)/2))) := by
  intro τ Y D Past H
  have hτ : IsStoppingTime ContinuousPath.canonicalFiltration τ :=
    ContinuousPath.isStoppingTime_exitTime Eᶜ hE.isClosed.isOpen_compl
  have hY : Measurable[hτ.measurableSpace] Y :=
    ContinuousPath.measurable_eval_untopD_stoppingTime_stopped τ hτ
  have hGeom := (C.hasBandBuffers hd hDw).2.2.2
  have hU (j : Fin J) := ((hGeom j).1).measurableSet
  have hW (j : Fin J) := ((hGeom j).2.2.1).measurableSet
  have hD : MeasurableSet D := measurableSet_leastCoverClass J _
    (measurableSet_bufferTrim J F hF C.inner C.outer hU hW) C.inner hU i
  have hPast (j : I) : MeasurableSet[hτ.measurableSpace] (Past j) :=
    (hD.inter (hA j)).preimage hY
  have hDisPast : Pairwise (Disjoint on Past) := by
    intro j l hjl
    apply Set.disjoint_left.mpr
    intro ω hωj hωl
    exact Set.disjoint_left.mp (hDis hjl) hωj.2 hωl.2
  have hCompact := (C.finePieceUnion_properties hd hE hDw hBig i L hL K hK hKball).1
  have hH (j : I) : MeasurableSet (H j) :=
    measurableSet_lt (ContinuousPath.measurable_exitTime _ Metric.isOpen_ball)
      (ContinuousPath.measurable_exitTime _ hCompact.isClosed.isOpen_compl)
  apply brownianPathLaw_countable_stopped_future_union_upper d σ τ hτ Past H hPast hDisPast hH
  intro x j
  have hMPast : MeasurableSet (Past j∩{ω | τ ω < ⊤}) :=
    (hτ.measurableSpace_le _ (hPast j)).inter
      (measurableSet_lt hτ.measurable' measurable_const)
  filter_upwards [ae_restrict_mem hMPast] with ω hω
  have hState : Y ω∈D∩A j := hω.1
  have hBound := brownian_certified_fine_band_survival C hd hE hDw hBig F i (Y ω) (z j)
    hState.1 (hBall j hState.2) L hL K hK hKball β hβK B hβE
  change brownianMotionE (Y ω) (H j) ≤ _
  rw [←ENNReal.ofReal_toReal (measure_ne_top (brownianMotionE (Y ω)) (H j))]
  exact ENNReal.ofReal_le_ofReal hBound

end HarmonicMeasure.Heat
