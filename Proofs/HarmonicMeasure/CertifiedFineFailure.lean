module

public import HarmonicMeasure.FineClassFutureFailure

@[expose] public section


/-! A complete constructed countable partition and its actual common future
failure bound, with no supplied ball-selection or stochastic bound premise. -/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Approximation
open scoped ENNReal NNReal Topology BigOperators Classical
namespace HarmonicMeasure.Heat
open MarkovProcess

def fineClassFutureFailureEvent
    {d n M bw J N : ℕ} {μ : Measure (GridSpace d)}
    {E G : Set (GridSpace d)} {w : ℝ}
    (C : PhysicalCapacityCertificate d μ E G n M bw J N w)
    (F : Set (GridSpace d)) (i : Fin J) {I : Type*}
    (z : I → C.classes i) (A : I → Set (GridSpace d))
    (L : NNReal) (hL : (2 : NNReal) ≤ L) (K : Set (GridSpace d)) :
    Set (ContinuousPath (GridSpace d)) :=
  let τ := ContinuousPath.exitTimeTop Eᶜ
  let Y := fun ω : ContinuousPath (GridSpace d) => ω ((τ ω).untopD 0)
  let D := leastCoverClass J (bufferTrim J F C.inner C.outer) C.inner i
  let Past := fun j => Y ⁻¹' (D∩A j)
  let H := fun j => {ω : ContinuousPath (GridSpace d) | ContinuousPath.exitTime
    (Metric.ball (z j : GridSpace d) ((C.radii i).radius (z j) ((C.radii i).triple+1)/2)) ω <
      ContinuousPath.exitTime (C.finePieceUnion i L hL K)ᶜ ω}
  ⋃ j,(Past j∩{ω | τ ω < ⊤})∩
    (fun ω => ContinuousPath.shift ((τ ω).untopD 0) ω) ⁻¹' H j

theorem exists_certified_fine_failure_partition
    {d n M bw J N : ℕ} {μ : Measure (GridSpace d)}
    {E G : Set (GridSpace d)} {w : ℝ}
    (C : PhysicalCapacityCertificate d μ E G n M bw J N w)
    (hd : 3 ≤ d) (hE : IsCompact E) (hDw : capacityWeightBound d ≤ w)
    (hBig : 5 ≤ (2 : ℝ)^(w/capacityWeightBound d))
    (F : Set (GridSpace d)) (hF : MeasurableSet F) (i : Fin J)
    (L : NNReal) (hL : (2 : NNReal) ≤ L)
    (K : Set (GridSpace d)) (hK : IsCompact K)
    (hKball : K⊆Metric.closedBall 0 (1/2 : ℝ))
    (β : ProbabilityMeasure (GridSpace d)) (hβK : (β : Measure (GridSpace d)) Kᶜ=0)
    (B : NNReal) (hβE : rieszEnergy (d-2) (β : Measure (GridSpace d)) ≤ (B : ENNReal))
    (σ : Measure (GridSpace d)) [IsProbabilityMeasure σ] :
    ∃ T : Set (C.classes i),T.Countable ∧ ∃ A : T → Set (GridSpace d),
      (∀ j,MeasurableSet (A j)) ∧ Pairwise (Disjoint on A) ∧
      (⋃ j,A j)=C.inner i ∧
      (∀ j,A j⊆Metric.ball (j.val : GridSpace d)
        ((C.radii i).radius j.val (C.radii i).triple)) ∧
      brownianPathLaw d σ (fineClassFutureFailureEvent C F i Subtype.val A L hL K) ≤
        ENNReal.ofReal (Real.exp (-(dyadicPieceCrossingConstant d B/(L : ℝ)^(d-2))*
          ((w-12*capacityWeightBound d)/2))) := by
  obtain ⟨T,hT,A,hAM,hDis,hUnion,hBall⟩ := C.exists_countable_inner_ball_partition i
  letI : Countable T := hT.to_subtype
  refine ⟨T,hT,A,hAM,hDis,hUnion,hBall,?_⟩
  exact countable_fine_class_future_failure_upper C hd hE hDw hBig F hF i
    Subtype.val A hAM hDis hBall L hL K hK hKball β hβK B hβE σ

end HarmonicMeasure.Heat
