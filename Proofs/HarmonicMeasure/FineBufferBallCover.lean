module

public import HarmonicMeasure.FineBallAvailability
public import HarmonicMeasure.FiniteFineAvailability

@[expose] public section


/-! The retained least-U class supplies the actual outside-outer events
needed for a whole fine-covered ball. Earlier-band mesh ordering and the
actual buffer distances, not an assumed availability conclusion, keep
all of its source points outside the deleted three-mesh neighbourhoods. -/
noncomputable section
open Set Filter Function Metric
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem fineSites_cover_ball_of_bufferTrim_class (J : ℕ)
    (E : Set X) (hE : TotallyBounded E) (F : Set X) (U V W : Fin J → Set X)
    (h : Fin J → NNReal) (hh : ∀ i,h i≠0) (b : Fin J → ℝ)
    (hBandOrder : ∀ i j,j < i → b i ≤ (h j : ℝ))
    (A : ℝ) (hA : 5 ≤ A)
    (hBuffer : ∀ i,∀ v∈V i,∀ u,u∉W i → (A-1)*(h i : ℝ) ≤ dist u v)
    (i : Fin J) (y z : X) (r R : ℝ)
    (hy : y∈leastCoverClass J (bufferTrim J F U W) U i)
    (hyBall : y∈Metric.ball z r) (hrR : 2*r ≤ R) (hRb : R ≤ b i)
    (hBallInV : Metric.ball z R⊆V i) :
    ∀ x∈E∩Metric.closedBall z (R/2),
      ∃ v∈fineSites E (extendBandSets J V) (extendBandMesh J h) i.val,dist x v ≤ (h i : ℝ) := by
  have hyOutside : ∀ j,j < i.val → y∉extendBandSets J W j := by
    intro j hj
    have hjJ : j < J := hj.trans i.isLt
    simpa only [extendBandSets,dif_pos hjJ] using
      leastCoverClass_outside_earlier_outer J F U W i ⟨j,hjJ⟩ hj y hy
  have hOrder : ∀ j,j < i.val → b i ≤ (extendBandMesh J h j : ℝ) := by
    intro j hj
    have hjJ : j < J := hj.trans i.isLt
    simpa only [extendBandMesh,dif_pos hjJ] using hBandOrder i ⟨j,hjJ⟩ hj
  have hInV : Metric.ball z R⊆extendBandSets J V i.val := by
    simpa only [extendBandSets,dif_pos i.isLt] using hBallInV
  have hBuf : ∀ j,j < i.val → ∀ v∈extendBandSets J V j,∀ u,u∉extendBandSets J W j →
      (A-1)*(extendBandMesh J h j : ℝ) ≤ dist u v := by
    intro j hj
    have hjJ : j < J := hj.trans i.isLt
    simpa only [extendBandSets,extendBandMesh,dif_pos hjJ] using hBuffer ⟨j,hjJ⟩
  simpa only [extendBandMesh,dif_pos i.isLt] using
    fineSites_cover_in_source_ball E hE (extendBandSets J V) (extendBandSets J W)
      (extendBandMesh J h) (extendBandMesh_ne_zero J h hh) i.val z y r R (b i) A hA
      hyBall hyOutside hrR hRb hOrder hInV hBuf

end HarmonicMeasure.Approximation
