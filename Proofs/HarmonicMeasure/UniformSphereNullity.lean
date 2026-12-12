module

public import HarmonicMeasure.TranslatedSphereNullity
public import UniformSphere

@[expose] public section


/-!
Exterior volume nullity for the normalised surface measure on spheres. The polar integration argument is given in `SphereSectionNullity`.
-/
noncomputable section
open Filter Set Function MeasureTheory Metric
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Potential

 theorem volume_null_of_uniform_sphere_translation_maps (d : ℕ) (hd : 1 ≤ d)
    (c : Euclidean d) (B : Set (Euclidean d)) (hB : MeasurableSet B)
    (r : ℝ) (hr : 0 < r) (houtside : B⊆(Metric.closedBall c r)ᶜ)
    (hnull : ∀ R : ℝ,r < R →
      Measure.map (fun x : Euclidean d => c+x) (uniformSphereMeasure d hd R) B=0) :
    volume B=0 := by
  letI : NeZero d := ⟨by omega⟩
  apply haar_null_of_normalized_translated_spheres (volume : Measure (Euclidean d)) c B hB r hr houtside
  intro R hR
  have ht : Measurable (fun x : Euclidean d => c+x) := by fun_prop
  have hs : Measurable (fun ω : Metric.sphere (0 : Euclidean d) 1 => R • (ω : Euclidean d)) := by fun_prop
  have hn := hnull R hR
  rw [uniformSphereMeasure,Measure.map_smul _ ht.aemeasurable,Measure.map_map ht hs] at hn
  simpa only [PDE.Internal.sphereMeasure,Function.comp_def] using hn

end HarmonicMeasure.Potential
