module

public import HarmonicMeasure.SourceFirstMatching

@[expose] public section


/-! The source-first class mismatch probability is genuinely bounded by the
capacity-band exponential. The selected ball partition and the exceptional
infinite-exit event are constructed and discharged in the proof. -/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Approximation
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Heat
open MarkovProcess
variable {d n M bw J N : ℕ} {μ : Measure (GridSpace d)}
  {E G : Set (GridSpace d)} {w : ℝ}

theorem sourceFirstClassFailureEvent_measure_le
    (C : PhysicalCapacityCertificate d μ E G n M bw J N w)
    (hd : 3 ≤ d) (hE : IsCompact E) (hDw : capacityWeightBound d ≤ w)
    (hBig : 5 ≤ (2 : ℝ)^(w/capacityWeightBound d))
    (F : Set (GridSpace d)) (hF : MeasurableSet F) (i : Fin J)
    (δ : ℝ) (k L : NNReal) (hk : k≠0) (hL : (2 : NNReal) ≤ L)
    (hnk : dyadicRadius n ≤ (k : ℝ)) (hδ : 4*(k : ℝ) ≤ δ)
    (K : Set (GridSpace d)) (hK : IsCompact K)
    (hKball : K⊆Metric.closedBall 0 (1/2 : ℝ))
    (hFixed : C.allPieceUnion F δ k hk L hL K=K)
    (β : ProbabilityMeasure (GridSpace d)) (hβK : (β : Measure (GridSpace d)) Kᶜ=0)
    (B : NNReal) (hβE : rieszEnergy (d-2) (β : Measure (GridSpace d)) ≤ (B : ENNReal))
    (σ : Measure (GridSpace d)) [IsProbabilityMeasure σ] :
    brownianPathLaw d σ (sourceFirstClassFailureEvent C F i L hL K) ≤
      ENNReal.ofReal (Real.exp (-(dyadicPieceCrossingConstant d B/(L : ℝ)^(d-2))*
        ((w-12*capacityWeightBound d)/2))) := by
  obtain ⟨T,hT,A,hAM,hDis,hUnion,hBall,hFailure⟩ :=
    exists_certified_fine_failure_partition C hd hE hDw hBig F hF i
      L hL K hK hKball β hβK B hβE σ
  letI : Countable T := hT.to_subtype
  let τ := ContinuousPath.exitTimeTop Eᶜ
  have hτ : IsStoppingTime ContinuousPath.canonicalFiltration τ :=
    ContinuousPath.isStoppingTime_exitTime Eᶜ hE.isClosed.isOpen_compl
  let Z := ⋃ j : T,{ω | τ ω < ⊤}∩
    (fun ω => ContinuousPath.shift ((τ ω).untopD 0) ω) ⁻¹'
      {η | ContinuousPath.exitTime (Metric.ball (j.val : GridSpace d)
        ((C.radii i).radius j.val ((C.radii i).triple+1)/2)) η=⊤}
  have hZero : brownianPathLaw d σ Z=0 :=
    brownianPathLaw_countable_shifted_ball_exit_infinite_null d (by omega) σ τ hτ
      (fun j : T => (j.val : GridSpace d))
      (fun j => (C.radii i).radius j.val ((C.radii i).triple+1)/2)
      (fun j => div_pos ((C.radii i).radius_bounds_extended j.val _).1 (by norm_num))
  calc
    _ ≤ brownianPathLaw d σ (fineClassFutureFailureEvent C F i Subtype.val A L hL K∪Z) :=
      measure_mono (sourceFirstClassFailureEvent_subset C hd hDw hBig F i Subtype.val A
        hUnion hBall δ k L hk hL hnk hδ K hK hKball hFixed)
    _ ≤ brownianPathLaw d σ (fineClassFutureFailureEvent C F i Subtype.val A L hL K)+
        brownianPathLaw d σ Z := measure_union_le _ _
    _ = brownianPathLaw d σ (fineClassFutureFailureEvent C F i Subtype.val A L hL K) := by
      rw [hZero,add_zero]
    _ ≤ _ := hFailure

end HarmonicMeasure.Heat
