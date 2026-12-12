module

public import BrownianPoleEquivalence
public import BrownianSphereLaw
public import NewtonianCanonicalProbability

@[expose] public section


/-!
Mutual absolute continuity of the equilibrium measure and Brownian exit laws from the exterior component. Averaging over a surrounding sphere and absolute continuity between poles give equivalence on all null sets.
-/
noncomputable section
open Set Filter MeasureTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Heat
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

theorem brownianExitLaw_mutually_ac_averaged_of_preconnected
    (d : ℕ) (hd : 3≤d) (U : Set (Ambient d)) (hU : IsOpen U) (hConn : IsPreconnected U)
    (σ : Measure (Ambient d)) [IsProbabilityMeasure σ] (hσ : σ Uᶜ=0)
    (x : Ambient d) (hx : x∈U) :
    (brownianExitLaw d U hU x ≪ brownianAveragedExitLaw d U hU σ) ∧
      (brownianAveragedExitLaw d U hU σ ≪ brownianExitLaw d U hU x) := by
  let κ := MarkovProcess.SubMarkovKernelSemigroup.IsConservative.exitLaw
    MarkovProcess.isConservative_heatSemigroupE U hU
  have hInside : ∀ᵐ y ∂σ,y∈U := by rw [ae_iff];exact hσ
  have hMeas (B : Set (Ambient d)) (hB : MeasurableSet B) :
      Measurable (fun y => brownianExitLaw d U hU y B) := κ.measurable_coe hB
  have hBind (B : Set (Ambient d)) (hB : MeasurableSet B) :
      brownianAveragedExitLaw d U hU σ B=∫⁻ y,brownianExitLaw d U hU y B ∂σ := by
    exact Measure.bind_apply hB κ.aemeasurable
  constructor
  · apply Measure.AbsolutelyContinuous.mk
    intro B hB hZero
    have hAE : ∀ᵐ y ∂σ,brownianExitLaw d U hU y B=0 :=
      (lintegral_eq_zero_iff (hMeas B hB)).mp ((hBind B hB).symm.trans hZero)
    obtain ⟨y,hy,hNull⟩ := (hInside.and hAE).exists
    exact brownianExitLaw_ac_of_preconnected d hd U hU hConn y x hy hx hNull
  · apply Measure.AbsolutelyContinuous.mk
    intro B hB hZero
    rw [hBind B hB]
    apply (lintegral_eq_zero_iff (hMeas B hB)).mpr
    exact hInside.mono fun y hy => brownianExitLaw_ac_of_preconnected d hd U hU hConn x y hx hy hZero

theorem canonicalCapacitaryMeasure_mutually_ac_brownian_of_preconnected
    (d : ℕ) (hd : 3≤d) (K : Set (Ambient d)) (hK : IsCompact K)
    (hConn : IsPreconnected Kᶜ) (x : Ambient d) (hx : x∉K) :
    (canonicalCapacitaryMeasure d hd K hK ≪ brownianExitLaw d Kᶜ hK.isClosed.isOpen_compl x) ∧
      (brownianExitLaw d Kᶜ hK.isClosed.isOpen_compl x ≪ canonicalCapacitaryMeasure d hd K hK) := by
  obtain ⟨R,hR,hSub⟩ := hK.isBounded.subset_ball_lt 0 (0 : Ambient d)
  let σ := uniformSphereMeasure d (by omega : 1≤d) R
  have hσ : σ (Kᶜ)ᶜ=0 := by
    simpa only [compl_compl] using uniformSphereMeasure_zero_of_subset_ball d (by omega) hR K hSub
  have hPair := brownianExitLaw_mutually_ac_averaged_of_preconnected d hd Kᶜ hK.isClosed.isOpen_compl
    hConn σ hσ x hx
  have hSphere : brownianAveragedExitLaw d Kᶜ hK.isClosed.isOpen_compl σ=
      newtonianSphereLevel d R • canonicalCapacitaryMeasure d hd K hK :=
    brownianAveragedExitLaw_uniformSphere_eq_scaled_canonical d hd hR K hK hSub
  have hc : newtonianSphereLevel d R≠0 := by
    rw [newtonianSphereLevel,div_eq_mul_inv]
    exact mul_ne_zero (newtonianCoefficient_pos d).ne' (ENNReal.inv_ne_zero.mpr (by finiteness))
  have hAvgE : brownianAveragedExitLaw d Kᶜ hK.isClosed.isOpen_compl σ ≪ canonicalCapacitaryMeasure d hd K hK := by
    intro B hZero
    rw [hSphere,Measure.smul_apply,hZero,smul_eq_mul,mul_zero]
  have hEAvg : canonicalCapacitaryMeasure d hd K hK ≪ brownianAveragedExitLaw d Kᶜ hK.isClosed.isOpen_compl σ := by
    intro B hZero
    rw [hSphere,Measure.smul_apply,smul_eq_mul] at hZero
    exact (mul_eq_zero.mp hZero).resolve_left hc
  exact ⟨hEAvg.trans hPair.2,hPair.1.trans hAvgE⟩

theorem canonicalEquilibriumProbability_mutually_ac_brownian_of_preconnected
    (d : ℕ) (hd : 3≤d) (K : Set (Ambient d)) (hK : IsCompact K)
    (hcap : newtonianCapacityOn d K≠0) (hConn : IsPreconnected Kᶜ)
    (x : Ambient d) (hx : x∉K) :
    ((canonicalEquilibriumProbability d hd K hK hcap : Measure (Ambient d)) ≪ 
      brownianExitLaw d Kᶜ hK.isClosed.isOpen_compl x) ∧
      (brownianExitLaw d Kᶜ hK.isClosed.isOpen_compl x ≪ 
        (canonicalEquilibriumProbability d hd K hK hcap : Measure (Ambient d))) := by
  obtain ⟨hEν,hνE⟩ := canonicalCapacitaryMeasure_mutually_ac_brownian_of_preconnected d hd K hK hConn x hx
  have hπE : (canonicalEquilibriumProbability d hd K hK hcap : Measure (Ambient d)) ≪ canonicalCapacitaryMeasure d hd K hK := by
    intro B hZero
    rw [canonicalEquilibriumProbability_coe,Measure.smul_apply,hZero,smul_eq_mul,mul_zero]
  have hEπ : canonicalCapacitaryMeasure d hd K hK ≪ (canonicalEquilibriumProbability d hd K hK hcap : Measure (Ambient d)) := by
    intro B hZero
    rw [canonicalCapacitaryMeasure_eq_capacity_smul_probability d hd K hK hcap,
      Measure.smul_apply,hZero,smul_eq_mul,mul_zero]
  exact ⟨hπE.trans hEν,hνE.trans hEπ⟩

theorem canonicalEquilibriumProbability_same_null_sets_brownian_of_preconnected
    (d : ℕ) (hd : 3≤d) (K : Set (Ambient d)) (hK : IsCompact K)
    (hcap : newtonianCapacityOn d K≠0) (hConn : IsPreconnected Kᶜ)
    (x : Ambient d) (hx : x∉K) :
    ∀ B : Set (Ambient d),(canonicalEquilibriumProbability d hd K hK hcap : Measure (Ambient d)) B=0 ↔
      brownianExitLaw d Kᶜ hK.isClosed.isOpen_compl x B=0 := by
  obtain ⟨hπν,hνπ⟩ := canonicalEquilibriumProbability_mutually_ac_brownian_of_preconnected d hd K hK hcap hConn x hx
  intro B
  exact ⟨fun h => hνπ h,fun h => hπν h⟩

end HarmonicMeasure.Heat
