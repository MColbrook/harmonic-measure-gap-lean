module

public import HarmonicMeasure.UniformSphereNullity
public import TranslatedUniformSphere

@[expose] public section


/-! Exterior volume nullity stated with the exact accepted ordinary
translatedUniformSphereMeasure definition. The proof is the pure Haar/polar
result; Brownian source results are not used in the proof term. -/
noncomputable section
open Filter Set Function MeasureTheory Metric
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Potential

 theorem volume_null_of_translatedUniformSphereMeasure (d : ℕ) (hd : 1 ≤ d)
    (c : Euclidean d) (B : Set (Euclidean d)) (hB : MeasurableSet B)
    (r : ℝ) (hr : 0 < r) (houtside : B⊆(Metric.closedBall c r)ᶜ)
    (hnull : ∀ R : ℝ,r < R → translatedUniformSphereMeasure d hd c R B=0) :
    volume B=0 := by
  apply volume_null_of_uniform_sphere_translation_maps d hd c B hB r hr houtside
  intro R hR
  simpa only [translatedUniformSphereMeasure_eq_map] using hnull R hR

end HarmonicMeasure.Potential
