module

public import HarmonicMeasure.FineMatchingEvents

@[expose] public section


/-! Deterministic source-first failure inclusion. The actual probability
estimate is supplied next from the constructed countable partition and the
proved Brownian crossing bound, rather than a matching-probability premise. -/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Approximation
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Heat
open MarkovProcess
variable {d n M bw J N : ℕ} {μ : Measure (GridSpace d)}
  {E G : Set (GridSpace d)} {w : ℝ}

theorem sourceFirstClassFailureEvent_subset
    (C : PhysicalCapacityCertificate d μ E G n M bw J N w)
    (hd : 3 ≤ d) (hDw : capacityWeightBound d ≤ w)
    (hBig : 5 ≤ (2 : ℝ)^(w/capacityWeightBound d))
    (F : Set (GridSpace d)) (i : Fin J)
    {I : Type*} (z : I → C.classes i) (A : I → Set (GridSpace d))
    (hUnion : (⋃ j,A j)=C.inner i)
    (hStarts : ∀ j,A j⊆Metric.ball (z j : GridSpace d)
      ((C.radii i).radius (z j) (C.radii i).triple))
    (δ : ℝ) (k L : NNReal) (hk : k≠0) (hL : (2 : NNReal) ≤ L)
    (hnk : dyadicRadius n ≤ (k : ℝ)) (hδ : 4*(k : ℝ) ≤ δ)
    (K : Set (GridSpace d)) (hK : IsCompact K)
    (hKball : K⊆Metric.closedBall 0 (1/2 : ℝ))
    (hFixed : C.allPieceUnion F δ k hk L hL K=K) :
    sourceFirstClassFailureEvent C F i L hL K⊆
      fineClassFutureFailureEvent C F i z A L hL K ∪
      ⋃ j,{ω | ContinuousPath.exitTimeTop Eᶜ ω < ⊤}∩
        (fun ω => ContinuousPath.shift ((ContinuousPath.exitTimeTop Eᶜ ω).untopD 0) ω) ⁻¹'
          {η | ContinuousPath.exitTime (Metric.ball (z j : GridSpace d)
            ((C.radii i).radius (z j) ((C.radii i).triple+1)/2)) η=⊤} := by
  intro ω hω
  obtain ⟨⟨hTE,hy,hOrder⟩,hNotMatch⟩ := hω
  have hyInner : ω ((ContinuousPath.exitTime Eᶜ ω).toNNReal)∈C.inner i := hy.1.2
  rw [←hUnion] at hyInner
  obtain ⟨j,hj⟩ := mem_iUnion.mp hyInner
  by_cases hFailure : ω∈fineClassFutureFailureEvent C F i z A L hL K
  · exact Or.inl hFailure
  · right
    by_contra hNotNull
    have hBall : ContinuousPath.exitTime (Metric.ball (z j : GridSpace d)
        ((C.radii i).radius (z j) ((C.radii i).triple+1)/2))
        (ContinuousPath.shift ((ContinuousPath.exitTime Eᶜ ω).toNNReal) ω) < ⊤ := by
      apply lt_top_iff_ne_top.mpr
      intro hInfinite
      apply hNotNull
      apply mem_iUnion.mpr
      refine ⟨j,hTE,?_⟩
      change ContinuousPath.exitTime (Metric.ball (z j : GridSpace d)
        ((C.radii i).radius (z j) ((C.radii i).triple+1)/2))
        (ContinuousPath.shift ((ContinuousPath.exitTimeTop Eᶜ ω).untopD 0) ω)=⊤
      simpa only [ContinuousPath.exitTimeTop_apply,ContinuousPath.untopD_exitTime] using hInfinite
    have hLocal : ContinuousPath.exitTime (C.finePieceUnion i L hL K)ᶜ
        (ContinuousPath.shift ((ContinuousPath.exitTime Eᶜ ω).toNNReal) ω) ≤
      ContinuousPath.exitTime (Metric.ball (z j : GridSpace d)
        ((C.radii i).radius (z j) ((C.radii i).triple+1)/2))
        (ContinuousPath.shift ((ContinuousPath.exitTime Eᶜ ω).toNNReal) ω) := by
      by_contra hNo
      apply hFailure
      apply mem_iUnion.mpr
      refine ⟨j,⟨⟨hy,?_⟩,hTE⟩,?_⟩
      · simpa only [ContinuousPath.exitTimeTop_apply,ContinuousPath.untopD_exitTime] using hj
      · change ContinuousPath.exitTime (Metric.ball (z j : GridSpace d)
          ((C.radii i).radius (z j) ((C.radii i).triple+1)/2))
          (ContinuousPath.shift ((ContinuousPath.exitTimeTop Eᶜ ω).untopD 0) ω) <
            ContinuousPath.exitTime (C.finePieceUnion i L hL K)ᶜ
              (ContinuousPath.shift ((ContinuousPath.exitTimeTop Eᶜ ω).untopD 0) ω)
        simpa only [ContinuousPath.exitTimeTop_apply,ContinuousPath.untopD_exitTime] using lt_of_not_ge hNo
    have ht : (((ContinuousPath.exitTime Eᶜ ω).toNNReal : NNReal) : ENNReal) ≤
        ContinuousPath.exitTime Kᶜ ω := by
      simpa only [ENNReal.coe_toNNReal hTE.ne] using hOrder
    have hSuccess := C.successful_local_hit_matches_fine_piece hd hDw hBig F i (z j)
      δ k L hk hL hnk hδ K hK hKball hFixed ω _ ht hy (hStarts j hj) hLocal hBall
    apply hNotMatch
    refine ⟨hTE,hSuccess.1,?_⟩
    obtain ⟨v,hv,hDist⟩ := hSuccess.2
    refine ⟨v,hv,hDist.trans ?_⟩
    have hb : (0 : ℝ) ≤ physicalBandLargeRadius n bw i := (dyadicRadius_pos _).le
    linarith only [hb]

end HarmonicMeasure.Heat
