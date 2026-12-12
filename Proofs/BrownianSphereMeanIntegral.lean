module

public import BrownianKilledPositive

@[expose] public section


/-! Literal Bochner means of Borel landing probabilities under the actual
ordinary surface law. Exact finite-sphere hitting and genuine capacitary
normalization identify every mean; no unspecified harmonic measure enters.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ENNReal NNReal Classical

namespace HarmonicMeasure.Potential

theorem integral_comparison_of_uniform_comparison {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (S : Set X) (hS : μ Sᶜ=0)
    (f : X → ℝ) (hf : Integrable f μ) (C : ℝ)
    (hC : ∀ x∈S,∀ y∈S,f x≤C*f y) (x : X) (hx : x∈S) :
    (∫ y,f y ∂μ)≤C*f x ∧ f x≤C*(∫ y,f y ∂μ) := by
  have hμ : μ.real univ=1 := by
    change (μ univ).toReal=1
    rw [measure_univ]
    rfl
  have ha : ∀ᵐ y ∂μ,y∈S := ae_iff.mpr hS
  constructor
  · have hh := integral_mono_ae hf (integrable_const (C*f x)) (by
      filter_upwards [ha] with y hy
      exact hC y hy x hx)
    simpa only [integral_const,hμ,one_smul] using hh
  · have hh := integral_mono_ae (integrable_const (f x)) (hf.const_mul C) (by
      filter_upwards [ha] with y hy
      exact hC x hx y hy)
    simpa only [integral_const,hμ,one_smul,integral_const_mul] using hh

end HarmonicMeasure.Potential
namespace HarmonicMeasure.Heat

theorem hittingProbability_integrable (d : ℕ) (U : Set (Ambient d)) (hU : IsOpen U)
    (A : Set (Ambient d)) (hA : MeasurableSet A) (μ : Measure (Ambient d)) [IsFiniteMeasure μ] :
    Integrable (hittingProbability d U hU A) μ := by
  apply Integrable.of_bound (hittingProbability_measurable d U hU A hA).aestronglyMeasurable 1
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (hittingProbability_bounds d U hU A x).1]
  exact (hittingProbability_bounds d U hU A x).2

theorem integral_hittingProbability_translatedUniformSphere (d : ℕ) (hd : 3≤d)
    (K : Set (Ambient d)) (hK : IsCompact K) (c : Ambient d) {r : ℝ} (hr : 0<r)
    (hKball : K⊆ball c r) (A : Set (Ambient d)) (hA : MeasurableSet A) :
    (∫ y,hittingProbability d Kᶜ hK.isClosed.isOpen_compl A y
      ∂translatedUniformSphereMeasure d (by omega) c r)=
        (newtonianSphereLevel d r*canonicalCapacitaryMeasure d hd K hK A).toReal := by
  have hm : Measurable (fun y => brownianExitLaw d Kᶜ hK.isClosed.isOpen_compl y A) :=
    (MarkovProcess.SubMarkovKernelSemigroup.IsConservative.exitLaw
      MarkovProcess.isConservative_heatSemigroupE Kᶜ hK.isClosed.isOpen_compl).measurable_coe hA
  have hh := congrArg (fun ν : Measure (Ambient d) => ν A)
    (brownianAveragedExitLaw_translatedUniformSphere_eq_scaled_canonical d hd c hr K hK hKball)
  rw [brownianAveragedExitLaw_apply d Kᶜ hK.isClosed.isOpen_compl _ A hA,
    Measure.smul_apply,smul_eq_mul] at hh
  change (∫ y,(brownianExitLaw d Kᶜ hK.isClosed.isOpen_compl y A).toReal
    ∂translatedUniformSphereMeasure d (by omega) c r)=_
  rw [integral_toReal hm.aemeasurable (ae_of_all _ fun y => measure_lt_top _ _),hh]

theorem integral_hittingProbability_eq_capacity_probability (d : ℕ) (hd : 3≤d)
    (K : Set (Ambient d)) (hK : IsCompact K) (hcap : newtonianCapacityOn d K≠0)
    (c : Ambient d) {r : ℝ} (hr : 0<r) (hKball : K⊆ball c r)
    (A : Set (Ambient d)) (hA : MeasurableSet A) :
    (∫ y,hittingProbability d Kᶜ hK.isClosed.isOpen_compl A y
      ∂translatedUniformSphereMeasure d (by omega) c r)=
        (newtonianSphereLevel d r*newtonianCapacityOn d K).toReal*
          (canonicalEquilibriumProbability d hd K hK hcap : Measure (Ambient d)).real A := by
  rw [integral_hittingProbability_translatedUniformSphere d hd K hK c hr hKball A hA,
    canonicalCapacitaryMeasure_eq_capacity_smul_probability d hd K hK hcap,
    Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_mul]
  change (newtonianSphereLevel d r).toReal*((newtonianCapacityOn d K).toReal*
    ((canonicalEquilibriumProbability d hd K hK hcap : Measure (Ambient d)) A).toReal)=
      (newtonianSphereLevel d r).toReal*(newtonianCapacityOn d K).toReal*
        ((canonicalEquilibriumProbability d hd K hK hcap : Measure (Ambient d)) A).toReal
  ring

end HarmonicMeasure.Heat
