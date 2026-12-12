module

public import HarmonicMeasure.BrownianPathMixture

@[expose] public section


/-! Exact finite-hit mass and normalized landing marginal under the genuine
ordinary surrounding-sphere Brownian start. Zero individual landing masses
are retained. Nonpolarity is needed only for normalization. -/
noncomputable section
open Filter Set Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Potential HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Heat
open MarkovProcess

theorem newtonianSphereLevel_ne_zero_of_pos_radius (d : ℕ) {R : ℝ} (hR : 0 < R) :
    newtonianSphereLevel d R≠0 := by
  unfold newtonianSphereLevel
  exact ENNReal.div_ne_zero.mpr ⟨(newtonianCoefficient_pos d).ne',
    ENNReal.pow_ne_top ENNReal.ofReal_ne_top⟩

theorem brownianPathLaw_sphere_finite_hit_mass (d : ℕ) (hd : 3 ≤ d)
    (c : Ambient d) {R : ℝ} (hR : 0 < R)
    (K : Set (Ambient d)) (hK : IsCompact K) (hKB : K⊆Metric.ball c R) :
    brownianPathLaw d (translatedUniformSphereMeasure d (by omega) c R)
      {ω | ContinuousPath.exitTime Kᶜ ω < ⊤}=
        newtonianSphereLevel d R*newtonianCapacityOn d K := by
  have hEvent : brownianHitEvent d Kᶜ univ={ω | ContinuousPath.exitTime Kᶜ ω < ⊤} := by
    ext ω
    simp only [brownianHitEvent,mem_ofPred_eq,mem_univ,and_true]
  rw [←hEvent,brownianPathLaw_sphere_hitEvent d hd c hR K hK hKB univ MeasurableSet.univ]
  obtain ⟨g,_hfinite,_hregular,_hcarried,_hEnergy,hMass,_hData⟩ :=
    canonicalCapacitaryMeasure_source_data d hd K hK
  rw [hMass]

theorem brownianPathLaw_sphere_normalized_hitEvent (d : ℕ) (hd : 3 ≤ d)
    (c : Ambient d) {R : ℝ} (hR : 0 < R)
    (K : Set (Ambient d)) (hK : IsCompact K) (hKB : K⊆Metric.ball c R)
    (hcap : newtonianCapacityOn d K≠0) (A : Set (Ambient d)) (hA : MeasurableSet A) :
    let ν := brownianPathLaw d (translatedUniformSphereMeasure d (by omega) c R)
    ν (brownianHitEvent d Kᶜ A)/ν {ω | ContinuousPath.exitTime Kᶜ ω < ⊤}=
      (canonicalEquilibriumProbability d hd K hK hcap : Measure (Ambient d)) A := by
  intro ν
  rw [brownianPathLaw_sphere_hitEvent d hd c hR K hK hKB A hA,
    brownianPathLaw_sphere_finite_hit_mass d hd c hR K hK hKB,
    canonicalCapacitaryMeasure_eq_capacity_smul_probability d hd K hK hcap,
    Measure.smul_apply,smul_eq_mul]
  have hNonzero : newtonianSphereLevel d R*newtonianCapacityOn d K≠0 :=
    mul_ne_zero (newtonianSphereLevel_ne_zero_of_pos_radius d hR) hcap
  have hFinite : newtonianSphereLevel d R*newtonianCapacityOn d K≠⊤ :=
    ENNReal.mul_ne_top (newtonianSphereLevel_ne_top d hd hR)
      (newtonianCapacityOn_ne_top d K hK (nonempty_of_newtonianCapacityOn_ne_zero d K hcap))
  calc
    _ = (newtonianSphereLevel d R*newtonianCapacityOn d K)*
        (newtonianSphereLevel d R*newtonianCapacityOn d K)⁻¹*
          (canonicalEquilibriumProbability d hd K hK hcap : Measure (Ambient d)) A := by
      rw [div_eq_mul_inv]
      ring
    _ = _ := by rw [ENNReal.mul_inv_cancel hNonzero hFinite,one_mul]

end HarmonicMeasure.Heat
