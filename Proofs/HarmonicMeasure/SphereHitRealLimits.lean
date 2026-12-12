module

public import HarmonicMeasure.SphereHitMassLimits

@[expose] public section


/-! Positive actual source-hit mass and denominator, their exact normalized
real ratio, and the actual real denominator limit used by finite entropy. -/
noncomputable section
open Filter Set Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Potential HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Heat
open MarkovProcess

theorem sphere_source_real_hit_data (d : ℕ) (hd : 3 ≤ d)
    (E : Set (Ambient d)) (hE : IsCompact E) (hEB : E⊆Metric.ball 0 (2 : ℝ))
    (hcap : newtonianCapacityOn d E≠0) (F : Set (Ambient d)) (hF : MeasurableSet F)
    (hFmass : (canonicalEquilibriumProbability d hd E hE hcap : Measure (Ambient d)) F≠0) :
    let ν := brownianPathLaw d (translatedUniformSphereMeasure d (by omega) 0 2)
    let D := (newtonianSphereLevel d 2*newtonianCapacityOn d E).toReal
    0 < ν.real (brownianHitEvent d Eᶜ F) ∧ 0 < D ∧
      ν.real (brownianHitEvent d Eᶜ F)/D=
        (canonicalEquilibriumProbability d hd E hE hcap : Measure (Ambient d)).real F := by
  intro ν D
  have hDen : 0 < D := ENNReal.toReal_pos
    (mul_ne_zero (newtonianSphereLevel_ne_zero_of_pos_radius d (by norm_num)) hcap)
    (ENNReal.mul_ne_top (newtonianSphereLevel_ne_top d hd (by norm_num))
      (newtonianCapacityOn_ne_top d E hE (nonempty_of_newtonianCapacityOn_ne_zero d E hcap)))
  have h := brownianPathLaw_sphere_normalized_hitEvent d hd 0 (by norm_num : (0 : ℝ) < 2)
    E hE hEB hcap F hF
  have hNorm := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_div,brownianPathLaw_sphere_finite_hit_mass d hd 0
    (by norm_num : (0 : ℝ) < 2) E hE hEB] at hNorm
  have hNormReal : ν.real (brownianHitEvent d Eᶜ F)/D=
      (canonicalEquilibriumProbability d hd E hE hcap : Measure (Ambient d)).real F := hNorm
  have hMass := (div_eq_iff hDen.ne').mp hNormReal
  have hFpositive : 0 < (canonicalEquilibriumProbability d hd E hE hcap : Measure (Ambient d)).real F :=
    ENNReal.toReal_pos hFmass (measure_ne_top _ _)
  exact ⟨by rw [hMass];exact mul_pos hFpositive hDen,hDen,hNormReal⟩

theorem tendsto_sphere_real_finite_hit_mass_of_capacity_tendsto (d : ℕ) (hd : 3 ≤ d)
    (E : Set (Ambient d)) (hE : IsCompact E) (hcapE : newtonianCapacityOn d E≠0)
    (K : ℕ → Set (Ambient d)) (hK : ∀ j,IsCompact (K j))
    (hKB : ∀ j,K j⊆Metric.ball 0 (2 : ℝ))
    (hCap : Tendsto (fun j => newtonianCapacityOn d (K j)) atTop (𝓝 (newtonianCapacityOn d E))) :
    let ν := brownianPathLaw d (translatedUniformSphereMeasure d (by omega) 0 2)
    Tendsto (fun j => ν.real {ω | ContinuousPath.exitTime (K j)ᶜ ω < ⊤}) atTop
      (𝓝 (newtonianSphereLevel d 2*newtonianCapacityOn d E).toReal) := by
  intro ν
  have hFinite : newtonianSphereLevel d 2*newtonianCapacityOn d E≠⊤ := ENNReal.mul_ne_top
    (newtonianSphereLevel_ne_top d hd (by norm_num))
    (newtonianCapacityOn_ne_top d E hE (nonempty_of_newtonianCapacityOn_ne_zero d E hcapE))
  have ht := tendsto_sphere_finite_hit_mass_of_capacity_tendsto d hd E K hK hKB hCap
  simpa only [Measure.real,Function.comp_def] using (ENNReal.tendsto_toReal hFinite).comp ht

end HarmonicMeasure.Heat
