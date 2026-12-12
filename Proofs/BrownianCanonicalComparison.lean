module

public import BrownianSphereMeanIntegral
public import BrownianTargetRestart

@[expose] public section


/-! Actual comparison of canonical capacitary measures obtained from
point-start Brownian landing comparisons on an ordinary containing sphere.
The exact finite-sphere identity and cancellation of its positive finite
coefficient are proved earlier; no measure-identification hypothesis is used.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ENNReal NNReal Classical

namespace HarmonicMeasure.Heat

theorem canonicalCapacitaryMeasure_comparison_of_sphere_hits (d : ℕ) (hd : 3≤d)
    (E : Set (Ambient d)) (hE : IsCompact E) (c : Ambient d) {R : ℝ} (hR : 0<R)
    (hEball : E⊆ball c R) (A B : Set (Ambient d)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (C : ℝ≥0∞)
    (hComp : ∀ x∈sphere c R,brownianExitLaw d Eᶜ hE.isClosed.isOpen_compl x A≤
      C*brownianExitLaw d Eᶜ hE.isClosed.isOpen_compl x B) :
    canonicalCapacitaryMeasure d hd E hE A≤C*canonicalCapacitaryMeasure d hd E hE B := by
  let θ := translatedUniformSphereMeasure d (by omega) c R
  let sphereLevel := newtonianSphereLevel d R
  have hsphereLevelt : sphereLevel≠⊤ := newtonianSphereLevel_ne_top d hd hR
  have hsphereLevel0 : sphereLevel≠0 := (ENNReal.div_pos (newtonianCoefficient_pos d).ne'
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)).ne'
  have hLaw := brownianAveragedExitLaw_translatedUniformSphere_eq_scaled_canonical d hd c hR E hE hEball
  have hAvg (S : Set (Ambient d)) (hS : MeasurableSet S) :
      (∫⁻ y,brownianExitLaw d Eᶜ hE.isClosed.isOpen_compl y S ∂θ)=
        sphereLevel*canonicalCapacitaryMeasure d hd E hE S := by
    rw [←brownianAveragedExitLaw_apply d Eᶜ hE.isClosed.isOpen_compl _ S hS,hLaw,
      Measure.smul_apply,smul_eq_mul]
  have hm : Measurable (fun x => brownianExitLaw d Eᶜ hE.isClosed.isOpen_compl x B) :=
    (MarkovProcess.SubMarkovKernelSemigroup.IsConservative.exitLaw
      MarkovProcess.isConservative_heatSemigroupE Eᶜ hE.isClosed.isOpen_compl).measurable_coe hB
  have hh : sphereLevel*canonicalCapacitaryMeasure d hd E hE A≤
      C*(sphereLevel*canonicalCapacitaryMeasure d hd E hE B) := by
    rw [←hAvg A hA,←hAvg B hB,←lintegral_const_mul C hm]
    apply lintegral_mono_ae
    filter_upwards [show ∀ᵐ y ∂θ,y∈sphere c R from ae_iff.mpr
      (translatedUniformSphereMeasure_carried d (by omega) c hR)] with y hy
    exact hComp y hy
  have hh' := mul_le_mul' (le_rfl : sphereLevel⁻¹≤sphereLevel⁻¹) hh
  have h1 : sphereLevel⁻¹*(sphereLevel*canonicalCapacitaryMeasure d hd E hE A)=
      canonicalCapacitaryMeasure d hd E hE A := by
    rw [←mul_assoc,ENNReal.inv_mul_cancel hsphereLevel0 hsphereLevelt,one_mul]
  have h2 : sphereLevel⁻¹*(C*(sphereLevel*canonicalCapacitaryMeasure d hd E hE B))=
      C*canonicalCapacitaryMeasure d hd E hE B := by
    calc
      _ = C*(sphereLevel⁻¹*sphereLevel)*canonicalCapacitaryMeasure d hd E hE B := by ring
      _ = _ := by rw [ENNReal.inv_mul_cancel hsphereLevel0 hsphereLevelt,mul_one]
  rwa [h1,h2] at hh'

theorem canonicalEquilibriumProbability_comparison_of_capacitary_comparison (d : ℕ) (hd : 3≤d)
    (E : Set (Ambient d)) (hE : IsCompact E) (hcap : newtonianCapacityOn d E≠0)
    (A B : Set (Ambient d)) (C : ℝ≥0∞)
    (hComp : canonicalCapacitaryMeasure d hd E hE A≤C*canonicalCapacitaryMeasure d hd E hE B) :
    (canonicalEquilibriumProbability d hd E hE hcap : Measure (Ambient d)) A≤
      C*(canonicalEquilibriumProbability d hd E hE hcap : Measure (Ambient d)) B := by
  rw [canonicalEquilibriumProbability_coe,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
  calc
    _ ≤ (newtonianCapacityOn d E)⁻¹*(C*canonicalCapacitaryMeasure d hd E hE B) := mul_le_mul' le_rfl hComp
    _ = _ := by ring

end HarmonicMeasure.Heat
