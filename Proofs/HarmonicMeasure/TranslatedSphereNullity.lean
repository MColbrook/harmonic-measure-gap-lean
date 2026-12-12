module

public import HarmonicMeasure.SphereSectionNullity

@[expose] public section


/-! Translation of the genuine Haar/polar nullity theorem. The normalized
surface measure is the actual Haar-to-sphere measure, pushed forward by the
literal map omega |-> c+R*omega. No Brownian fact is imported. -/
noncomputable section
open Filter Set Function MeasureTheory Metric
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Potential
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
  [SecondCountableTopology X] [Nontrivial X]

 theorem haar_null_of_normalized_translated_spheres (μ : Measure X) [μ.IsAddHaarMeasure]
    (c : X) (B : Set X) (hB : MeasurableSet B) (r : ℝ) (hr : 0 < r)
    (houtside : B⊆(Metric.closedBall c r)ᶜ)
    (hnull : ∀ R : ℝ,r < R →
      ((μ.toSphere univ)⁻¹ • Measure.map
        (fun ω : Metric.sphere (0 : X) 1 => c+R • (ω : X)) μ.toSphere) B=0) : μ B=0 := by
  let B' := (fun x : X => c+x) ⁻¹' B
  have hB' : MeasurableSet B' := hB.preimage (by fun_prop : Measurable (fun x : X => c+x))
  have houtside' : B'⊆(Metric.closedBall (0 : X) r)ᶜ := by
    intro x hx hxball
    apply houtside hx
    simpa only [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,sub_zero] using hxball
  have hraw : μ B'=0 := by
    apply haar_null_of_normalized_spheres_outside_ball μ B' hB' r hr houtside'
    intro R hR
    have h := hnull R hR
    rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply (by fun_prop) hB] at h
    rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply (by fun_prop) hB']
    convert h using 1 <;> rfl
  simpa only [B',measure_preimage_add] using hraw

end HarmonicMeasure.Potential
