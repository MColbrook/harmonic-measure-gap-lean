module

public import HarmonicMeasure.CertificateSelectedLevels
public import HarmonicMeasure.TrimmedSourceCrossing

@[expose] public section


/-! The selected middle-to-outer capacity interval of the actual physical
certificate yields the reverse source-hitting estimate. No source-capacity
sum or stochastic crossing conclusion is assumed. -/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Approximation
open scoped ENNReal NNReal Topology BigOperators Classical
namespace HarmonicMeasure.Heat
open MarkovProcess

theorem brownian_certified_source_band_survival
    {d n M bw J N : ℕ} {μ : Measure (GridSpace d)}
    {E G : Set (GridSpace d)} {w : ℝ}
    (C : PhysicalCapacityCertificate d μ E G n M bw J N w)
    (hd : 3 ≤ d) (hE : IsCompact E) (hw : 0 ≤ w)
    (i : Fin J) (z : C.classes i) (x : GridSpace d)
    (hx : x∈Metric.ball (z : GridSpace d)
      (2*(C.radii i).radius z ((C.radii i).triple+1))) :
    (brownianMotionE x {ω | ContinuousPath.exitTime
      (Metric.ball (z : GridSpace d) ((C.radii i).radius z ((C.radii i).triple+2)/2)) ω <
      ContinuousPath.exitTime Eᶜ ω}).toReal ≤
      Real.exp (-dyadicSourceCrossingConstant d*((w-14*capacityWeightBound d)/2)) := by
  let a := (C.radii i).selectedLevel z ((C.radii i).triple+2)
  let b := (C.radii i).selectedLevel z ((C.radii i).triple+1)
  have hTotal := (C.radii i).capacity_between_selectedLevels z
    ((C.radii i).triple+1) ((C.radii i).triple+2) (by omega)
    (by have := (C.radii i).triple_lt;omega)
  have hx' : x∈Metric.ball (z : GridSpace d) (2*dyadicRadius b) := by
    simpa only [b,←CapacityRadiusCertificate.radius_eq_dyadic_selectedLevel] using hx
  have hBound := brownian_trimmed_source_band_crossing d hd E hE z a b w hw hTotal x hx'
  simpa only [a,←CapacityRadiusCertificate.radius_eq_dyadic_selectedLevel] using hBound

end HarmonicMeasure.Heat
