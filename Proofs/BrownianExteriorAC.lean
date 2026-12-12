module

public import BrownianRestartNull
public import HarmonicMeasure.TranslatedUniformSphereNullity

@[expose] public section


/-! Genuine exterior absolute continuity of actual Brownian hitting law
with respect to the literal canonical capacitary source. The containing
closed ball excludes the starting point. Exact surrounding-sphere laws
give surface-a.e. nullity; the proved polar theorem gives exterior volume
nullity, and actual deterministic Brownian restart gives every exterior
starting point. No all-component absolute continuity is asserted.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ENNReal

namespace HarmonicMeasure.Heat

theorem brownianExitLaw_ae_volume_zero_of_canonical_null_exterior
    (d : ℕ) (hd : 3 ≤ d) (K : Set (Ambient d)) (hK : IsCompact K)
    (c : Ambient d) (r : ℝ) (hr : 0 < r) (hsub : K ⊆ closedBall c r)
    (A : Set (Ambient d)) (hA : MeasurableSet A)
    (hzero : canonicalCapacitaryMeasure d hd K hK A = 0) :
    ∀ᵐ y : Ambient d ∂volume,
      y ∉ closedBall c r → brownianExitLaw d Kᶜ hK.isClosed.isOpen_compl y A = 0 := by
  let κ := MarkovProcess.SubMarkovKernelSemigroup.IsConservative.exitLaw
    MarkovProcess.isConservative_heatSemigroupE Kᶜ hK.isClosed.isOpen_compl
  let B : Set (Ambient d) := {y | y ∉ closedBall c r ∧ κ y A ≠ 0}
  have hm : Measurable (fun y => κ y A) := κ.measurable_coe hA
  have hB : MeasurableSet B :=
    isClosed_closedBall.measurableSet.compl.inter (measurableSet_eq_fun hm measurable_const).compl
  have hvol : volume B = 0 := by
    apply volume_null_of_translatedUniformSphereMeasure d (by omega) c B hB r hr
      (fun y hy => hy.1)
    intro R hR
    have hR0 : 0 < R := hr.trans hR
    have hsubR : K ⊆ ball c R := fun y hy => (closedBall_subset_ball hR) (hsub hy)
    have havg : brownianAveragedExitLaw d Kᶜ hK.isClosed.isOpen_compl
        (translatedUniformSphereMeasure d (by omega) c R) A = 0 := by
      rw [brownianAveragedExitLaw_translatedUniformSphere_eq_scaled_canonical d hd c hR0 K hK hsubR,
        Measure.smul_apply, hzero, smul_eq_mul, mul_zero]
    rw [brownianAveragedExitLaw, Measure.bind_apply hA κ.aemeasurable] at havg
    have hAE : ∀ᵐ y ∂translatedUniformSphereMeasure d (by omega) c R, κ y A = 0 :=
      (lintegral_eq_zero_iff hm).mp havg
    exact measure_mono_null (fun y hy => hy.2) (ae_iff.mp hAE)
  apply ae_iff.mpr
  simpa only [not_imp, B, κ, brownianExitLaw] using hvol

theorem brownianExitLaw_absolutelyContinuous_canonical_of_outside_ball
    (d : ℕ) (hd : 3 ≤ d) (K : Set (Ambient d)) (hK : IsCompact K)
    (x c : Ambient d) (r : ℝ) (hsub : K ⊆ closedBall c r)
    (hx : x ∉ closedBall c r) (hr : 0 < r) :
    brownianExitLaw d Kᶜ hK.isClosed.isOpen_compl x ≪ canonicalCapacitaryMeasure d hd K hK := by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hzero
  apply brownianExitLaw_null_of_ae_volume_null_on_open d Kᶜ hK.isClosed.isOpen_compl
    (closedBall c r)ᶜ isClosed_closedBall.isOpen_compl
    (fun y hy hmem => hy (hsub hmem)) A hA
    (brownianExitLaw_ae_volume_zero_of_canonical_null_exterior d hd K hK c r hr hsub A hA hzero) x hx


end HarmonicMeasure.Heat
