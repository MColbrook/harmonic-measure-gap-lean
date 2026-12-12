module

public import HarmonicMeasure.SphereHitMasses

@[expose] public section


/-! One positive finite source constant, chosen before all physical stages,
controls genuine ordinary-sphere Brownian source hits in every class-scale
closed ball. It follows from actual restricted equilibrium ball growth. -/
noncomputable section
open Filter Set Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Potential HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Heat
open MarkovProcess

theorem exists_sphere_restricted_growth_constant (d : ℕ) (hd : 3 ≤ d)
    (E : Set (Ambient d)) (hE : IsCompact E) (hEB : E⊆Metric.ball 0 (2 : ℝ))
    (hcap : newtonianCapacityOn d E≠0) (F : Set (Ambient d)) (hF : MeasurableSet F)
    (C s : ℝ) (hC : 0 < C)
    (hGrowth : ∀ x r,0 < r →
      (canonicalEquilibriumProbability d hd E hE hcap : Measure (Ambient d)).real (F∩Metric.ball x r)
        ≤ C*r^s) :
    let ν := brownianPathLaw d (translatedUniformSphereMeasure d (by omega) 0 2)
    ∃ B : ℝ,0 < B ∧ ∀ x b,0 < b →
      ν.real (brownianHitEvent d Eᶜ (F∩Metric.closedBall x (3*b))) ≤ B*b^s := by
  intro ν
  let a := newtonianSphereLevel d 2*newtonianCapacityOn d E
  have ha0 : a≠0 := mul_ne_zero (newtonianSphereLevel_ne_zero_of_pos_radius d (by norm_num)) hcap
  have haFin : a≠⊤ := ENNReal.mul_ne_top
    (newtonianSphereLevel_ne_top d hd (by norm_num))
    (newtonianCapacityOn_ne_top d E hE (nonempty_of_newtonianCapacityOn_ne_zero d E hcap))
  refine ⟨a.toReal*C*(4 : ℝ)^s,mul_pos (mul_pos (ENNReal.toReal_pos ha0 haFin) hC)
    (Real.rpow_pos_of_pos (by norm_num) _),?_⟩
  intro x b hb
  have hRadius : 3*b < 4*b := by linarith only [hb]
  have hSub : brownianHitEvent d Eᶜ (F∩Metric.closedBall x (3*b))⊆
      brownianHitEvent d Eᶜ (F∩Metric.ball x (4*b)) := by
    intro ω hω
    exact ⟨hω.1,hω.2.1,Metric.closedBall_subset_ball hRadius hω.2.2⟩
  have hIdentity : ν.real (brownianHitEvent d Eᶜ (F∩Metric.ball x (4*b)))=
      a.toReal*(canonicalEquilibriumProbability d hd E hE hcap : Measure (Ambient d)).real
        (F∩Metric.ball x (4*b)) := by
    change (ν (brownianHitEvent d Eᶜ (F∩Metric.ball x (4*b)))).toReal=_
    rw [brownianPathLaw_sphere_hitEvent d hd 0 (by norm_num : (0 : ℝ) < 2) E hE hEB
      (F∩Metric.ball x (4*b)) (hF.inter Metric.isOpen_ball.measurableSet),
      canonicalCapacitaryMeasure_eq_capacity_smul_probability d hd E hE hcap,
      Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_mul]
    simp only [a,ENNReal.toReal_mul,Measure.real,mul_assoc]
  calc
    _ ≤ ν.real (brownianHitEvent d Eᶜ (F∩Metric.ball x (4*b))) := measureReal_mono hSub
    _ = _ := hIdentity
    _ ≤ a.toReal*(C*(4*b)^s) := by
      gcongr
      exact hGrowth x (4*b) (by linarith only [hb])
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hb.le]
      ring

end HarmonicMeasure.Heat
