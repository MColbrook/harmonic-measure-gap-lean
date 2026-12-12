module

public import HarmonicMeasure.CertifiedSourceCrossing
public import HarmonicMeasure.CountableStoppedUpper

@[expose] public section


/-! The reverse source-capacity estimate is applied at the actual target hit
and summed over disjoint measurable landing pieces. Infinite times retained. -/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Approximation
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Heat
open MarkovProcess

theorem countable_fine_landing_source_future_failure_upper
    {d n M bw J N : ℕ} {μ : Measure (GridSpace d)}
    {E G : Set (GridSpace d)} {w : ℝ}
    (C : PhysicalCapacityCertificate d μ E G n M bw J N w)
    (hd : 3 ≤ d) (hE : IsCompact E) (hw : 0 ≤ w) (i : Fin J)
    (Target : Set (GridSpace d)) (hTarget : IsClosed Target)
    {I : Type*} [Countable I] (z : I → C.classes i)
    (A : I → Set (GridSpace d)) (hA : ∀ j,MeasurableSet (A j))
    (hDis : Pairwise (Disjoint on A))
    (hStarts : ∀ j,A j⊆Metric.ball (z j : GridSpace d)
      (2*(C.radii i).radius (z j) ((C.radii i).triple+1)))
    (σ : Measure (GridSpace d)) [IsProbabilityMeasure σ] :
    let τ := ContinuousPath.exitTimeTop Targetᶜ
    let Y := fun ω : ContinuousPath (GridSpace d) => ω ((τ ω).untopD 0)
    let H := fun j => {ω : ContinuousPath (GridSpace d) | ContinuousPath.exitTime
      (Metric.ball (z j : GridSpace d) ((C.radii i).radius (z j) ((C.radii i).triple+2)/2)) ω <
      ContinuousPath.exitTime Eᶜ ω}
    brownianPathLaw d σ (⋃ j,(Y ⁻¹' A j∩{ω | τ ω < ⊤})∩
      (fun ω => ContinuousPath.shift ((τ ω).untopD 0) ω) ⁻¹' H j) ≤
      ENNReal.ofReal (Real.exp (-dyadicSourceCrossingConstant d*
        ((w-14*capacityWeightBound d)/2))) := by
  intro τ Y H
  have hτ : IsStoppingTime ContinuousPath.canonicalFiltration τ :=
    ContinuousPath.isStoppingTime_exitTime Targetᶜ hTarget.isOpen_compl
  have hY : Measurable[hτ.measurableSpace] Y :=
    ContinuousPath.measurable_eval_untopD_stoppingTime_stopped τ hτ
  have hPast (j : I) : MeasurableSet[hτ.measurableSpace] (Y ⁻¹' A j) := (hA j).preimage hY
  have hDisPast : Pairwise (Disjoint on (fun j => Y ⁻¹' A j)) := by
    intro j l hjl
    exact (hDis hjl).preimage Y
  have hH (j : I) : MeasurableSet (H j) :=
    measurableSet_lt (ContinuousPath.measurable_exitTime _ Metric.isOpen_ball)
      (ContinuousPath.measurable_exitTime _ hE.isClosed.isOpen_compl)
  apply brownianPathLaw_countable_stopped_future_union_upper d σ τ hτ _ H hPast hDisPast hH
  intro x j
  have hMPast : MeasurableSet (Y ⁻¹' A j∩{ω | τ ω < ⊤}) :=
    (hτ.measurableSpace_le _ (hPast j)).inter
      (measurableSet_lt hτ.measurable' measurable_const)
  filter_upwards [ae_restrict_mem hMPast] with ω hω
  have hBound := brownian_certified_source_band_survival C hd hE hw i (z j) (Y ω)
    (hStarts j hω.1)
  change brownianMotionE (Y ω) (H j) ≤ _
  rw [←ENNReal.ofReal_toReal (measure_ne_top (brownianMotionE (Y ω)) (H j))]
  exact ENNReal.ofReal_le_ofReal hBound

end HarmonicMeasure.Heat
