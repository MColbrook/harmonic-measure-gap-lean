module

public import BrownianHittingProbability
public import Mathlib.Probability.Kernel.Composition.MeasureComp

@[expose] public section


/-! Literal Brownian exit laws averaged over a starting measure. All
identities concern the actual pinned exit kernel. Tonelli and the proved
point-start domination give potential domination of the averaged law.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ENNReal

namespace HarmonicMeasure.Heat

def brownianAveragedExitLaw (d : ℕ) (U : Set (Ambient d)) (hU : IsOpen U)
    (σ : Measure (Ambient d)) : Measure (Ambient d) :=
  (MarkovProcess.SubMarkovKernelSemigroup.IsConservative.exitLaw
    MarkovProcess.isConservative_heatSemigroupE U hU) ∘ₘ σ

instance isFiniteMeasure_brownianAveragedExitLaw (d : ℕ) (U : Set (Ambient d))
    (hU : IsOpen U) (σ : Measure (Ambient d)) [IsFiniteMeasure σ] :
    IsFiniteMeasure (brownianAveragedExitLaw d U hU σ) := by
  let κ := MarkovProcess.SubMarkovKernelSemigroup.IsConservative.exitLaw
    MarkovProcess.isConservative_heatSemigroupE U hU
  let _ : IsFiniteKernel κ := ⟨⟨1, by simp, fun x => brownianExitLaw_mass_le_one d U hU x⟩⟩
  change IsFiniteMeasure (κ ∘ₘ σ)
  infer_instance

theorem lintegral_brownianAveragedExitLaw (d : ℕ) (U : Set (Ambient d)) (hU : IsOpen U)
    (σ : Measure (Ambient d)) (F : Ambient d → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F z ∂brownianAveragedExitLaw d U hU σ) =
      ∫⁻ x, ∫⁻ z, F z ∂brownianExitLaw d U hU x ∂σ := by
  exact Measure.lintegral_bind
    (MarkovProcess.SubMarkovKernelSemigroup.IsConservative.exitLaw
      MarkovProcess.isConservative_heatSemigroupE U hU).aemeasurable hF.aemeasurable

theorem brownianAveragedExitLaw_potential_le (d : ℕ) (hd : 3 ≤ d)
    (U : Set (Ambient d)) (hU : IsOpen U) (σ : Measure (Ambient d)) (y : Ambient d) :
    newtonianPotential d (brownianAveragedExitLaw d U hU σ) y ≤ newtonianPotential d σ y := by
  have hm : Measurable (fun z : Ambient d => newtonianKernel d y z) :=
    ((newtonianKernel_continuous d hd).comp
      ((continuous_const : Continuous (fun _ : Ambient d => y)).prodMk continuous_id)).measurable
  change (∫⁻ z, newtonianKernel d y z ∂brownianAveragedExitLaw d U hU σ) ≤ _
  rw [lintegral_brownianAveragedExitLaw d U hU σ _ hm]
  exact lintegral_mono (fun x => newtonianPotential_brownianExitLaw_le_kernel d hd U hU x y)

theorem brownianAveragedExitLaw_carried_closed (d : ℕ) (K : Set (Ambient d))
    (hK : IsClosed K) (σ : Measure (Ambient d)) (hσ : σ K = 0) :
    brownianAveragedExitLaw d Kᶜ hK.isOpen_compl σ Kᶜ = 0 := by
  rw [brownianAveragedExitLaw, Measure.bind_apply hK.measurableSet.compl
    (MarkovProcess.SubMarkovKernelSemigroup.IsConservative.exitLaw
      MarkovProcess.isConservative_heatSemigroupE Kᶜ hK.isOpen_compl).aemeasurable]
  calc
    _ = ∫⁻ _x, (0 : ℝ≥0∞) ∂σ := by
      apply lintegral_congr_ae
      filter_upwards [show ∀ᵐ x ∂σ, x ∉ K from ae_iff.mpr (by simpa using hσ)] with x hx
      exact brownianExitLaw_carried_closed d K hK hx
    _ = 0 := lintegral_zero

theorem brownianAveragedExitLaw_mass_eq_mixedEnergy (d : ℕ) (hd : 3 ≤ d)
    (K : Set (Ambient d)) (hK : IsCompact K) (σ : Measure (Ambient d))
    (hσ : σ K = 0) :
    brownianAveragedExitLaw d Kᶜ hK.isClosed.isOpen_compl σ univ =
      newtonianMixedEnergy d σ (canonicalCapacitaryMeasure d hd K hK) := by
  rw [brownianAveragedExitLaw, Measure.bind_apply MeasurableSet.univ
    (MarkovProcess.SubMarkovKernelSemigroup.IsConservative.exitLaw
      MarkovProcess.isConservative_heatSemigroupE Kᶜ hK.isClosed.isOpen_compl).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [show ∀ᵐ x ∂σ, x ∉ K from ae_iff.mpr (by simpa using hσ)] with x hx
  exact brownianExitLaw_mass_eq_canonical_potential d hd K hK hx


end HarmonicMeasure.Heat
