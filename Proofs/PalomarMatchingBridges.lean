module

public import PalomarGeometricDefinitions
public import PalomarAnalyticStatementBridges
public import HarmonicMeasure.CertifiedMatchedApproximation

@[expose] public section

set_option backward.proofsInPublic true


/-! Kernel proof of literal construction-data transport. The input records
contain geometric, capacity and retained-measure data only; all Brownian
crossing and matching estimates come from the already proved actual theorem. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace BigOperators
namespace PalomarHarmonic
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

def RadiusCertificate.toNative {d p L N} {σ : Measure (E d)} {K Z} {w}
    (C : RadiusCertificate d σ K Z p L N w) :
    HarmonicMeasure.Approximation.CapacityRadiusCertificate d σ K Z p L N w where
  offset := C.offset
  offset_le := C.offset_le
  offset_strict := C.offset_strict
  radius_strict := C.radius_strict
  radius_bounds := C.radius_bounds
  radius_gap := C.radius_gap
  capacity_interval := C.capacity_interval
  triple := C.triple
  triple_lt := C.triple_lt
  annulus_mass := C.annulus_mass

def PhysicalCertificate.toNative {d n M b J N} {σ : Measure (E d)} {K G} {w}
    (C : PhysicalCertificate d σ K G n M b J N w) :
    HarmonicMeasure.Approximation.PhysicalCapacityCertificate d σ K G n M b J N w where
  classes := C.classes
  measurable_subset := C.measurable_subset
  disjoint := C.disjoint
  union_eq := C.union_eq
  threshold := C.threshold
  earlier := C.earlier
  nonempty_order := C.nonempty_order
  radii i := (C.radii i).toNative

def CertifiedSequence.toNative {d C0} {σ : Measure (E d)} {K F} {c η} {G}
    (C : CertifiedSequence d σ K F c G C0 η) :
    HarmonicMeasure.Approximation.CertifiedApproximationSequence d σ K F c G C0 η where
  bands := C.bands
  bands_pos := C.bands_pos
  bandwidth := C.bandwidth
  bands_bound := C.bands_bound
  bandwidth_bound := C.bandwidth_bound
  bands_cover := C.bands_cover
  shift := C.shift
  stage j := (C.stage j).toNative
  admissible := C.admissible
  trim_measurable := C.trim_measurable
  trim_mass_bound := C.trim_mass_bound
  missing_tendsto_zero := C.missing_tendsto_zero

theorem RadiusCertificate.toNative_radius {d p L N} {σ : Measure (E d)} {K Z} {w}
    (C : RadiusCertificate d σ K Z p L N w) : C.toNative.radius=C.radius := rfl

theorem PhysicalCertificate.toNative_inner {d n M b J N} {σ : Measure (E d)} {K G} {w}
    (C : PhysicalCertificate d σ K G n M b J N w) : C.toNative.inner=C.inner := rfl

theorem PhysicalCertificate.toNative_middle {d n M b J N} {σ : Measure (E d)} {K G} {w}
    (C : PhysicalCertificate d σ K G n M b J N w) : C.toNative.middle=C.middle := rfl

theorem PhysicalCertificate.toNative_outer {d n M b J N} {σ : Measure (E d)} {K G} {w}
    (C : PhysicalCertificate d σ K G n M b J N w) : C.toNative.outer=C.outer := rfl

theorem fineSites_eq_native {d : ℕ} (K : Set (E d)) (V : ℕ→Set (E d))
    (h : ℕ→NNReal) (n : ℕ) :
    fineSites K V h n=HarmonicMeasure.Approximation.fineSites K V h n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [fineSites,HarmonicMeasure.Approximation.fineSites]
    congr 1
    congr 1
    apply congrArg
    funext j
    rw [ih j j.isLt]

end PalomarHarmonic
