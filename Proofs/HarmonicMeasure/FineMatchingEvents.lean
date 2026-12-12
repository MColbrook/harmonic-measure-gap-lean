module

public import HarmonicMeasure.PhysicalSuccessfulHit
public import HarmonicMeasure.PhysicalReverseSuccessfulHit
public import HarmonicMeasure.CertifiedFineFailure
public import HarmonicMeasure.FineLandingSourceFailure
public import HarmonicMeasure.StoppedBallFinite

@[expose] public section


/-! Literal first-hit matching events for the actual physical fine pieces.
The existential piece index is equivalent to the unique finite IFS piece index
once the already proved physical fixed-point and disjointness identities apply.
No capacity estimate or matching probability is assumed in these definitions. -/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Approximation
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Heat
open MarkovProcess
variable {d n M bw J N : ℕ} {μ : Measure (GridSpace d)}
  {E G : Set (GridSpace d)} {w : ℝ}

def fineClassMatchEvent
    (C : PhysicalCapacityCertificate d μ E G n M bw J N w)
    (i : Fin J) (L : NNReal) (hL : (2 : NNReal) ≤ L) (K : Set (GridSpace d)) :
    Set (ContinuousPath (GridSpace d)) :=
  {ω | ContinuousPath.exitTime Eᶜ ω < ⊤ ∧ ContinuousPath.exitTime Kᶜ ω < ⊤ ∧
    ∃ v : fineSites E (extendBandSets J C.middle)
        (extendBandMesh J (physicalBandMesh n M bw)) i.val,
      ω ((ContinuousPath.exitTime Kᶜ ω).toNNReal)∈C.fineSitePiece i L hL K v ∧
      dist (ω ((ContinuousPath.exitTime Eᶜ ω).toNNReal)) (v : GridSpace d) ≤
        3*physicalBandLargeRadius n bw i}

def sourceFirstClassFailureEvent
    (C : PhysicalCapacityCertificate d μ E G n M bw J N w)
    (F : Set (GridSpace d)) (i : Fin J) (L : NNReal) (hL : (2 : NNReal) ≤ L)
    (K : Set (GridSpace d)) : Set (ContinuousPath (GridSpace d)) :=
  {ω | ContinuousPath.exitTime Eᶜ ω < ⊤ ∧
    ω ((ContinuousPath.exitTime Eᶜ ω).toNNReal)∈
      leastCoverClass J (bufferTrim J F C.inner C.outer) C.inner i ∧
    ContinuousPath.exitTime Eᶜ ω ≤ ContinuousPath.exitTime Kᶜ ω} \
      fineClassMatchEvent C i L hL K

end HarmonicMeasure.Heat
