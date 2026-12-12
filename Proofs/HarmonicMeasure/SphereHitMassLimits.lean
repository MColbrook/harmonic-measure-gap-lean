module

public import HarmonicMeasure.SphereHitMasses

@[expose] public section


/-! Source missing-mass and finite-hit denominator limits follow from the
actual canonical probability/capacity data under one fixed ordinary sphere
Brownian start. They are not assumed as new stochastic convergence inputs. -/
noncomputable section
open Filter Set Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Potential HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Heat
open MarkovProcess

theorem tendsto_sphere_source_missing_hit_mass_zero (d : ℕ) (hd : 3 ≤ d)
    (E : Set (Ambient d)) (hE : IsCompact E) (hEB : E⊆Metric.ball 0 (2 : ℝ))
    (hcap : newtonianCapacityOn d E≠0)
    (F : Set (Ambient d)) (hF : MeasurableSet F)
    (A : ℕ → Set (Ambient d)) (hA : ∀ j,MeasurableSet (A j))
    (hMissing : Tendsto (fun j =>
      (canonicalEquilibriumProbability d hd E hE hcap : Measure (Ambient d)) (F\A j))
      atTop (𝓝 0)) :
    let ν := brownianPathLaw d (translatedUniformSphereMeasure d (by omega) 0 2)
    Tendsto (fun j => ν (brownianHitEvent d Eᶜ (F\A j))) atTop (𝓝 0) := by
  intro ν
  let c := newtonianSphereLevel d 2*newtonianCapacityOn d E
  have hFinite : c≠⊤ := ENNReal.mul_ne_top
    (newtonianSphereLevel_ne_top d hd (by norm_num))
    (newtonianCapacityOn_ne_top d E hE (nonempty_of_newtonianCapacityOn_ne_zero d E hcap))
  have hIdentity (j : ℕ) : ν (brownianHitEvent d Eᶜ (F\A j))=
      c*(canonicalEquilibriumProbability d hd E hE hcap : Measure (Ambient d)) (F\A j) := by
    rw [brownianPathLaw_sphere_hitEvent d hd 0 (by norm_num : (0 : ℝ) < 2) E hE hEB
      (F\A j) (hF.diff (hA j)),
      canonicalCapacitaryMeasure_eq_capacity_smul_probability d hd E hE hcap,
      Measure.smul_apply,smul_eq_mul]
    exact (mul_assoc _ _ _).symm
  have ht := ENNReal.Tendsto.const_mul hMissing (Or.inr hFinite)
  simpa only [mul_zero] using ht.congr' (Eventually.of_forall (fun j => (hIdentity j).symm))

theorem tendsto_sphere_finite_hit_mass_of_capacity_tendsto (d : ℕ) (hd : 3 ≤ d)
    (E : Set (Ambient d)) (K : ℕ → Set (Ambient d)) (hK : ∀ j,IsCompact (K j))
    (hKB : ∀ j,K j⊆Metric.ball 0 (2 : ℝ))
    (hCap : Tendsto (fun j => newtonianCapacityOn d (K j)) atTop (𝓝 (newtonianCapacityOn d E))) :
    let ν := brownianPathLaw d (translatedUniformSphereMeasure d (by omega) 0 2)
    Tendsto (fun j => ν {ω | ContinuousPath.exitTime (K j)ᶜ ω < ⊤}) atTop
      (𝓝 (newtonianSphereLevel d 2*newtonianCapacityOn d E)) := by
  intro ν
  have ht := ENNReal.Tendsto.const_mul hCap
    (Or.inr (newtonianSphereLevel_ne_top d hd (by norm_num : (0 : ℝ) < 2)))
  exact ht.congr' (Eventually.of_forall (fun j =>
    (brownianPathLaw_sphere_finite_hit_mass d hd 0 (by norm_num : (0 : ℝ) < 2)
      (K j) (hK j) (hKB j)).symm))

end HarmonicMeasure.Heat
