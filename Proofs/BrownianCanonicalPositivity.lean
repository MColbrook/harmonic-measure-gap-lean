module

public import BrownianSphereMeanIntegral

@[expose] public section


/-! Positivity of the literal canonical probability from genuine Brownian
landing positivity on an ordinary containing sphere. The exact finite-sphere
identity is used, not a measure-comparison or full-support premise. -/
noncomputable section
open Set MeasureTheory Metric
open HarmonicMeasure.Potential HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Heat

theorem canonicalProbability_positive_of_sphere_hits (d : ℕ) (hd : 3≤d)
    (E : Set (Ambient d)) (hE : IsCompact E) (hcap : newtonianCapacityOn d E≠0)
    (c : Ambient d) {R : ℝ} (hR : 0<R) (hEball : E⊆ball c R)
    (A : Set (Ambient d)) (hA : MeasurableSet A)
    (hPos : ∀ x∈sphere c R,0<hittingProbability d Eᶜ hE.isClosed.isOpen_compl A x) :
    0<(canonicalEquilibriumProbability d hd E hE hcap : Measure (Ambient d)).real A := by
  let θ := translatedUniformSphereMeasure d (by omega) c R
  let f := hittingProbability d Eᶜ hE.isClosed.isOpen_compl A
  have hf : Integrable f θ := hittingProbability_integrable d _ _ A hA θ
  have hpos : ∀ᵐ x ∂θ,0<f x := by
    filter_upwards [show ∀ᵐ x ∂θ,x∈sphere c R from ae_iff.mpr
      (translatedUniformSphereMeasure_carried d (by omega) c hR)] with x hx
    exact hPos x hx
  have hs : θ (Function.support f)=1 := by
    rw [←measure_univ (μ:=θ)]
    apply measure_congr
    filter_upwards [hpos] with x hx
    change (f x≠0)=True
    exact propext (iff_true_intro (ne_of_gt hx))
  have hi : 0<∫ x,f x ∂θ :=
    (integral_pos_iff_support_of_nonneg (fun x=>(hittingProbability_bounds d _ _ A x).1) hf).2
      (by rw [hs];norm_num)
  change 0<∫ x,hittingProbability d Eᶜ hE.isClosed.isOpen_compl A x
    ∂translatedUniformSphereMeasure d (by omega) c R at hi
  rw [integral_hittingProbability_eq_capacity_probability d hd E hE hcap c hR hEball A hA] at hi
  by_contra hp
  have hn := mul_nonpos_of_nonneg_of_nonpos
    (ENNReal.toReal_nonneg : 0≤(newtonianSphereLevel d R*newtonianCapacityOn d E).toReal) (le_of_not_gt hp)
  exact (not_lt_of_ge hn) hi

end HarmonicMeasure.Heat
