module

public import HarmonicMeasure.ClopenProbability
public import HarmonicMeasure.PrefixAlgebra

@[expose] public section


/-!
# Actual finite-prefix tests determine stationary coding laws

No Radon replacement or abstract invariant-measure premise is inserted. The
actual clopen prefix indicators turn continuous-test invariance of the actual
Cesaro cluster measure into equality of its genuine shifted Borel measure.
-/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal Topology BoundedContinuousFunction
namespace HarmonicMeasure.Symbolic
open FractalGeometry
variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
variable [MeasurableSpace I] [BorelSpace I]

theorem continuous_futureBlock (n : ℕ) : Continuous (futureBlock (I := I) n) :=
  continuous_pi fun k => continuous_apply (k : ℕ)

theorem isClopen_futureCylinder {n : ℕ} (w : Fin n → I) : IsClopen (futureCylinder w) := by
  rw [futureCylinder_eq_preimage]
  exact (isClopen_discrete {w}).preimage (continuous_futureBlock n)

/-- Exact finite-prefix equality extends to every Borel set, with no
stationarity hypothesis on either finite measure. -/
theorem measure_eq_of_futureCylinder_eq {μ ν : Measure (ℕ → I)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hcyl : ∀ (n : ℕ) (w : Fin n → I),μ (futureCylinder w)=ν (futureCylinder w)) : μ=ν := by
  apply le_antisymm
  · have h : μ≤(1 : ℝ≥0∞) • ν := le_of_futureCylinder_le ENNReal.one_ne_top
      (fun n w => by simpa only [one_mul] using (hcyl n w).le)
    simpa only [one_smul] using h
  · have h : ν≤(1 : ℝ≥0∞) • μ := le_of_futureCylinder_le ENNReal.one_ne_top
      (fun n w => by simpa only [one_mul] using (hcyl n w).symm.le)
    simpa only [one_smul] using h

theorem shift_measurePreserving_of_integral_invariance
    (ν : Measure (ℕ → I)) [IsFiniteMeasure ν]
    (hInv : ∀ g : (ℕ → I) →ᵇ ℝ,(∫ y,(g ∘ shiftPlus) y ∂ν)=∫ y,g y ∂ν) :
    MeasurePreserving shiftPlus ν ν := by
  have hθ : Measurable (shiftPlus : (ℕ → I) → ℕ → I) :=
    continuous_shiftPlus.measurable
  refine ⟨hθ,?_⟩
  apply measure_eq_of_futureCylinder_eq
  intro n w
  let g := BoundedContinuousFunction.indicator (futureCylinder w) (isClopen_futureCylinder w)
  have hh : (ν.map shiftPlus).real (futureCylinder w)=ν.real (futureCylinder w) := by
    rw [← integral_clopen_indicator (ν.map shiftPlus) _ (isClopen_futureCylinder w),
      integral_map hθ.aemeasurable g.continuous.aestronglyMeasurable]
    exact (hInv g).trans (integral_clopen_indicator ν _ (isClopen_futureCylinder w))
  rw [← ofReal_measureReal,← ofReal_measureReal,hh]

/-- Actual Cesaro compactness now gives an actual stationary one-sided law. -/
theorem exists_cesaro_stationary_probability (μ : Measure (ℕ → I)) [IsProbabilityMeasure μ] :
    ∃ ν : ProbabilityMeasure (ℕ → I),
      MapClusterPt ν atTop (cesaroProbability shiftPlus continuous_shiftPlus μ) ∧
      MeasurePreserving shiftPlus (ν : Measure (ℕ → I)) (ν : Measure (ℕ → I)) := by
  obtain ⟨ν,hν,hinv⟩ := exists_cesaro_cluster_integral_invariant shiftPlus continuous_shiftPlus μ
  refine ⟨ν,hν,?_⟩
  exact shift_measurePreserving_of_integral_invariance (I := I) (ν : Measure (ℕ → I)) hinv

end HarmonicMeasure.Symbolic
