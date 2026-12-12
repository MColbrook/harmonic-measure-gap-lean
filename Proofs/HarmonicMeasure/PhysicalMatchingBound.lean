module

public import HarmonicMeasure.PhysicalMatchingEvent
public import HarmonicMeasure.SourceFirstMatchingBound
public import HarmonicMeasure.TargetFirstMatchingBound

@[expose] public section


/-! An actual global physical matching-error bound, with no supplied
one-sided or two-sided matching estimate. The two exponentials come from
genuine certified capacity crossings and strong Markov, including equality
of the finite hitting times and the infinite-time exceptional events. -/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Approximation
open scoped ENNReal NNReal Topology BigOperators Classical
namespace HarmonicMeasure.Heat
open MarkovProcess
variable {d n M bw J N : ℕ} {μ : Measure (GridSpace d)}
  {E G : Set (GridSpace d)} {w : ℝ}

theorem physicalMatchingEvent_source_failure_measure_le
    (C : PhysicalCapacityCertificate d μ E G n M bw J N w)
    (hd : 3 ≤ d) (hE : IsCompact E) (hDw : capacityWeightBound d ≤ w)
    (hBig : 5 ≤ (2 : ℝ)^(w/capacityWeightBound d))
    (F : Set (GridSpace d)) (hF : MeasurableSet F)
    (δ : ℝ) (k L : NNReal) (hk : k≠0) (hL : (2 : NNReal) ≤ L)
    (hnk : dyadicRadius n ≤ (k : ℝ)) (hδ : 4*(k : ℝ) ≤ δ)
    (K : Set (GridSpace d)) (hK : IsCompact K)
    (hKball : K⊆Metric.closedBall 0 (1/2 : ℝ))
    (hFixed : C.allPieceUnion F δ k hk L hL K=K)
    (β : ProbabilityMeasure (GridSpace d)) (hβK : (β : Measure (GridSpace d)) Kᶜ=0)
    (B : NNReal) (hβE : rieszEnergy (d-2) (β : Measure (GridSpace d)) ≤ (B : ENNReal))
    (σ : Measure (GridSpace d)) [IsProbabilityMeasure σ] :
    let Coarse := ⋃ v : coarseSites E F δ k,affineDilation (v : GridSpace d) (k/L)
      (div_ne_zero hk (ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : NNReal) < 2) hL))) '' K
    brownianPathLaw d σ (brownianHitEvent d Eᶜ F\physicalMatchingEvent C F L hL K) ≤
      brownianPathLaw d σ (brownianHitEvent d Eᶜ (F\bufferTrim J F C.inner C.outer))+
      brownianPathLaw d σ (coarseLandingBeforeSourceEvent d E F K Coarse)+
      (J : ENNReal)*(ENNReal.ofReal (Real.exp (-(dyadicPieceCrossingConstant d B/(L : ℝ)^(d-2))*
        ((w-12*capacityWeightBound d)/2)))+
        ENNReal.ofReal (Real.exp (-dyadicSourceCrossingConstant d*((w-14*capacityWeightBound d)/2)))) := by
  intro Coarse
  let ν := brownianPathLaw d σ
  let Loss := brownianHitEvent d Eᶜ (F\bufferTrim J F C.inner C.outer)
  let CoarseEvent := coarseLandingBeforeSourceEvent d E F K Coarse
  let S := fun i : Fin J => sourceFirstClassFailureEvent C F i L hL K
  let T := fun i : Fin J => targetFirstClassFailureEvent C i L hL K
  let p := ENNReal.ofReal (Real.exp (-(dyadicPieceCrossingConstant d B/(L : ℝ)^(d-2))*
    ((w-12*capacityWeightBound d)/2)))
  let q := ENNReal.ofReal (Real.exp (-dyadicSourceCrossingConstant d*((w-14*capacityWeightBound d)/2)))
  have hCover : K⊆(⋃ i : Fin J,C.finePieceUnion i L hL K)∪Coarse := by
    change K⊆C.allPieceUnion F δ k hk L hL K
    rw [hFixed]
  have hS (i : Fin J) : ν (S i) ≤ p := sourceFirstClassFailureEvent_measure_le C hd hE hDw hBig
    F hF i δ k L hk hL hnk hδ K hK hKball hFixed β hβK B hβE σ
  have hT (i : Fin J) : ν (T i) ≤ q := targetFirstClassFailureEvent_measure_le C hd hE
    ((capacityWeightBound_pos d hd).le.trans hDw) hBig i L hL K hK hKball σ
  calc
    _ ≤ ν (Loss∪(CoarseEvent∪((⋃ i,S i)∪⋃ i,T i))) :=
      measure_mono (physicalMatchingEvent_source_failure_subset C F Coarse L hL K hK.isClosed hCover)
    _ ≤ ν Loss+(ν CoarseEvent+(ν (⋃ i,S i)+ν (⋃ i,T i))) := by
      apply (measure_union_le (μ := ν) _ _).trans
      apply add_le_add le_rfl
      apply (measure_union_le (μ := ν) _ _).trans
      exact add_le_add le_rfl (measure_union_le (μ := ν) _ _)
    _ ≤ ν Loss+(ν CoarseEvent+((∑ i,ν (S i))+(∑ i,ν (T i)))) := by
      gcongr
      · simpa only [tsum_fintype] using (measure_iUnion_le (μ := ν) S)
      · simpa only [tsum_fintype] using (measure_iUnion_le (μ := ν) T)
    _ ≤ ν Loss+(ν CoarseEvent+((∑ _i : Fin J,p)+(∑ _i : Fin J,q))) := by
      gcongr
      · exact hS _
      · exact hT _
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring

end HarmonicMeasure.Heat
