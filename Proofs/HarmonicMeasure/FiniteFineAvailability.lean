module

public import HarmonicMeasure.FineAvailability
public import HarmonicMeasure.BufferedTrimming

@[expose] public section


/-! The retained least-U classes are covered by the actual recursively staged
maximal separated sets, after extending the finite band data to natural indices. -/
noncomputable section
open Filter Set Function MeasureTheory Metric
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

def extendBandSets (J : ℕ) (V : Fin J → Set X) (n : ℕ) : Set X :=
  if hn : n<J then V ⟨n,hn⟩ else ∅
def extendBandMesh (J : ℕ) (h : Fin J → NNReal) (n : ℕ) : NNReal :=
  if hn : n<J then h ⟨n,hn⟩ else 1

 theorem extendBandMesh_ne_zero (J : ℕ) (h : Fin J → NNReal) (hh : ∀ i,h i≠0) :
    ∀ n,extendBandMesh J h n≠0 := by
  intro n
  by_cases hn : n<J
  · simpa only [extendBandMesh,dif_pos hn] using hh ⟨n,hn⟩
  · simp only [extendBandMesh,dif_neg hn,ne_eq,one_ne_zero,not_false_eq_true]

 theorem fineSites_cover_bufferTrim_classes (J : ℕ) (E : Set X) (hE : TotallyBounded E)
    (F : Set X) (hFE : F⊆E) (U V W : Fin J → Set X)
    (hUV : ∀ i,U i⊆V i) (hVW : ∀ i,V i⊆W i)
    (h : Fin J → NNReal) (hh : ∀ i,h i≠0) (A : ℝ) (hA : 5≤A)
    (hbuffer : ∀ i,∀ z∈V i,∀ y,y∉W i → (A-1)*(h i : ℝ)≤dist y z) :
    ∀ (i : Fin J) x,x∈leastCoverClass J (bufferTrim J F U W) U i →
      ∃ z∈fineSites E (extendBandSets J V) (extendBandMesh J h) i.val,dist x z≤h i := by
  intro i x hx
  have hxE : x∈E := hFE hx.1.1.1.1
  have hxV : x∈extendBandSets J V i.val := by
    simpa only [extendBandSets,dif_pos i.isLt] using hUV i hx.1.2
  have hVWnat : ∀ j,extendBandSets J V j⊆extendBandSets J W j := by
    intro j
    by_cases hj : j<J
    · simpa only [extendBandSets,dif_pos hj] using hVW ⟨j,hj⟩
    · simp only [extendBandSets,dif_neg hj,subset_refl]
  have hout : ∀ j,j < i.val → x∉extendBandSets J W j := by
    intro j hj
    have hjJ : j<J := lt_trans hj i.isLt
    simpa only [extendBandSets,dif_pos hjJ] using
      leastCoverClass_outside_earlier_outer J F U W i ⟨j,hjJ⟩ hj x hx
  have hb : ∀ j,j < i.val → ∀ z∈extendBandSets J V j,∀ y,y∉extendBandSets J W j →
      (A-1)*(extendBandMesh J h j : ℝ)≤dist y z := by
    intro j hj
    have hjJ : j<J := lt_trans hj i.isLt
    simpa only [extendBandSets,extendBandMesh,dif_pos hjJ] using hbuffer ⟨j,hjJ⟩
  simpa only [extendBandMesh,dif_pos i.isLt] using
    fineSites_cover_of_exponential_buffer E hE (extendBandSets J V) (extendBandSets J W)
      (extendBandMesh J h) (extendBandMesh_ne_zero J h hh) i.val x hxE hxV hVWnat hout A hA hb

end HarmonicMeasure.Approximation
