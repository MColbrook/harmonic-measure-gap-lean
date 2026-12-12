module

public import BrownianAveragedExit
public import BrownianHitShift
public import TranslatedUniformSphere

@[expose] public section


/-! One genuine path law starts Brownian motion from a specified starting
measure. Its finite-hit marginal is exactly the existing averaged exit law;
ordinary surrounding-sphere starts give the canonical capacitary source. -/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Heat
open MarkovProcess

def brownianPathLaw (d : ℕ) (σ : Measure (Ambient d)) :
    Measure (ContinuousPath (Ambient d)) := σ.bind brownianMotionE

theorem brownianPathLaw_univ (d : ℕ) (σ : Measure (Ambient d)) :
    brownianPathLaw d σ univ=σ univ := by
  rw [brownianPathLaw,Measure.bind_apply MeasurableSet.univ brownianMotionE.measurable.aemeasurable]
  simp only [measure_univ,lintegral_one]

instance brownianPathLaw_isProbability (d : ℕ) (σ : Measure (Ambient d))
    [IsProbabilityMeasure σ] : IsProbabilityMeasure (brownianPathLaw d σ) :=
  ⟨by rw [brownianPathLaw_univ,measure_univ]⟩

theorem brownianPathLaw_hitEvent (d : ℕ) (σ : Measure (Ambient d))
    (U : Set (Ambient d)) (hU : IsOpen U) (B : Set (Ambient d)) (hB : MeasurableSet B) :
    brownianPathLaw d σ (brownianHitEvent d U B)=brownianAveragedExitLaw d U hU σ B := by
  rw [brownianPathLaw,Measure.bind_apply (measurableSet_brownianHitEvent d U hU B hB)
    brownianMotionE.measurable.aemeasurable]
  rw [brownianAveragedExitLaw,Measure.bind_apply hB
    (SubMarkovKernelSemigroup.IsConservative.exitLaw isConservative_heatSemigroupE U hU).aemeasurable]
  exact lintegral_congr_ae (ae_of_all σ (fun x => (brownianExitLaw_apply_hitEvent d U hU x B hB).symm))

theorem brownianPathLaw_sphere_hitEvent (d : ℕ) (hd : 3 ≤ d)
    (c : Ambient d) {R : ℝ} (hR : 0 < R)
    (K : Set (Ambient d)) (hK : IsCompact K) (hsub : K⊆Metric.ball c R)
    (B : Set (Ambient d)) (hB : MeasurableSet B) :
    brownianPathLaw d (translatedUniformSphereMeasure d (by omega) c R)
      (brownianHitEvent d Kᶜ B)=
      newtonianSphereLevel d R*canonicalCapacitaryMeasure d hd K hK B := by
  rw [brownianPathLaw_hitEvent d _ Kᶜ hK.isClosed.isOpen_compl B hB,
    brownianAveragedExitLaw_translatedUniformSphere_eq_scaled_canonical d hd c hR K hK hsub]
  exact Measure.smul_apply _ _ _

end HarmonicMeasure.Heat
