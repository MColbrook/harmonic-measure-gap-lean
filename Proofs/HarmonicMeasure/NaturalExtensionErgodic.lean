module

public import HarmonicMeasure.OneSidedErgodic

@[expose] public section


noncomputable section
open MeasureTheory Filter Set Function
open scoped ENNReal Topology
namespace HarmonicMeasure.Symbolic
open FractalGeometry
variable {I : Type*} [Finite I] [MeasurableSpace I] [MeasurableSingletonClass I]

/-- The actual stationary natural extension of an ergodic future law is ergodic. -/
theorem ergodic_of_ergodic_map_eta {μ : Measure (ℤ → I)} [IsProbabilityMeasure μ]
    {ν : Measure (ℕ → I)} [IsProbabilityMeasure ν]
    (hμ : MeasurePreserving (shift 1) μ μ) (hν : Ergodic shiftPlus ν)
    (hmap : μ.map eta = ν) : Ergodic (shift 1) μ := by
  apply Ergodic.of_preimage_eq hμ
  intro A hA hInv
  let μA := μ.restrict A
  have hAinv : MeasurePreserving (shift 1) μA μA := by
    simpa only [hInv] using hμ.restrict_preimage hA
  have hAC : μA.map eta ≪ ν := by
    rw [← hmap]
    exact (Measure.map_mono Measure.restrict_le_self measurable_eta).absolutelyContinuous
  obtain ⟨c,hc⟩ := hν.eq_smul_of_absolutelyContinuous (map_eta_invariant hAinv) hAC
  have hcu : c = μ A := by
    have he := congrArg (fun κ : Measure (ℕ → I) => κ univ) hc
    simpa [Measure.map_apply measurable_eta, μA, Measure.restrict_apply] using he.symm
  rw [hcu] at hc
  have : IsFiniteMeasure ((μ A) • μ) := by
    constructor
    simpa only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one] using
      measure_lt_top μ A
  have hsInv : MeasurePreserving (shift 1) ((μ A) • μ) ((μ A) • μ) := by
    refine ⟨hμ.measurable, ?_⟩
    rw [Measure.map_smul,hμ.map_eq]
    exact (measurable_shift 1).aemeasurable
  have hsMap : μA.map eta = (((μ A) • μ).map eta) := by
    rw [Measure.map_smul,hmap]
    · exact hc
    · exact measurable_eta.aemeasurable
  have heq := measure_eq_of_map_eta_eq hAinv hsInv hsMap
  have hidem : μ A = μ A * μ A := by
    have he := congrArg (fun κ : Measure (ℤ → I) => κ A) heq
    simpa [μA,Measure.restrict_apply hA,Measure.smul_apply,smul_eq_mul] using he
  rw [eventuallyEmptyOrUniv_iff]
  by_cases hz : μ A = 0
  · exact Or.inr (measure_eq_zero_iff_ae_notMem.mp hz)
  · have hOne : μ A = 1 :=
      (ENNReal.mul_right_inj hz (measure_ne_top μ A)).mp (by simpa using hidem.symm)
    left
    apply mem_ae_iff.mpr
    exact (prob_compl_eq_zero_iff₀ hA.nullMeasurableSet).mpr hOne

/-- An ergodic one-sided probability has a genuine ergodic two-sided extension. -/
theorem exists_ergodic_map_eta_eq {ν : Measure (ℕ → I)} [IsProbabilityMeasure ν]
    (hν : Ergodic shiftPlus ν) :
    ∃ μ : Measure (ℤ → I), IsProbabilityMeasure μ ∧ Ergodic (shift 1) μ ∧ μ.map eta = ν := by
  obtain ⟨μ,hprob,hinv,hmap⟩ := FractalGeometry.exists_map_eta_eq hν.toMeasurePreserving
  have := hprob
  exact ⟨μ,hprob,ergodic_of_ergodic_map_eta hinv hν hmap,hmap⟩

end HarmonicMeasure.Symbolic
