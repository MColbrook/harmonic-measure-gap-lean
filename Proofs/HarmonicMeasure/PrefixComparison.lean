module

public import HarmonicMeasure.SymbolicCesaroDensity

@[expose] public section


/-!
# The manuscript prefix comparison constructs a stationary companion

The premise is exactly a comparison of actual prefix/tail Borel event masses,
including zero cylinders. Summing a genuine finite-prefix partition gives
the actual iterate-pushforward bounds. Actual Cesaro compactness and clopen
measure comparison then construct the stationary companion inside those
bounds; no invariant-law existence or density comparison is assumed.
-/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal Topology
namespace HarmonicMeasure.Symbolic
open FractalGeometry
variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

structure PrefixComparison (rho : Measure (ℕ → I)) (a b : ℝ) : Prop where
  lower : ∀ (n : ℕ) (w : Fin n → I) (D : Set (ℕ → I)),MeasurableSet D →
    ENNReal.ofReal a*rho (futureCylinder w)*rho D≤
      rho (futureCylinder w ∩ shiftPlus^[n] ⁻¹' D)
  upper : ∀ (n : ℕ) (w : Fin n → I) (D : Set (ℕ → I)),MeasurableSet D →
    rho (futureCylinder w ∩ shiftPlus^[n] ⁻¹' D)≤
      ENNReal.ofReal b*rho (futureCylinder w)*rho D

theorem sum_measure_prefix_inter (rho : Measure (ℕ → I)) (n : ℕ) (D : Set (ℕ → I)) :
    (∑ w : Fin n → I,rho (futureCylinder w ∩ D))=rho D := by
  calc
    _ = ∑ w : Fin n → I,rho.restrict D (futureCylinder w) := by
      apply Finset.sum_congr rfl
      intro w _
      rw [Measure.restrict_apply (measurableSet_futureCylinder w)]
    _ = rho.restrict D univ := by
      have h := measure_futureBlock_preimage (rho.restrict D) n Finset.univ
      simpa only [Finset.coe_univ,preimage_univ] using h.symm
    _ = rho D := by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]

theorem PrefixComparison.iterate_bounds {rho : Measure (ℕ → I)} [IsProbabilityMeasure rho]
    {a b : ℝ} (hpc : PrefixComparison rho a b) (j : ℕ) :
    (ENNReal.ofReal a • rho≤(fun μ : Measure (ℕ → I) => μ.map shiftPlus)^[j] rho) ∧
    ((fun μ : Measure (ℕ → I) => μ.map shiftPlus)^[j] rho≤ENNReal.ofReal b • rho) := by
  have hθ : Measurable (shiftPlus : (ℕ → I) → ℕ → I) :=
    Measurable.of_eval fun k => measurable_pi_apply (k+1)
  have hsum : (∑ w : Fin j → I,rho (futureCylinder w))=1 := by
    simpa only [inter_univ,measure_univ] using sum_measure_prefix_inter rho j univ
  have hRaw (A : Set (ℕ → I)) (hA : MeasurableSet A) :
      ENNReal.ofReal a*rho A≤rho (shiftPlus^[j] ⁻¹' A) ∧
      rho (shiftPlus^[j] ⁻¹' A)≤ENNReal.ofReal b*rho A := by
    have hl := Finset.sum_le_sum (fun w (_ : w∈Finset.univ) => hpc.lower j w A hA)
    have hu := Finset.sum_le_sum (fun w (_ : w∈Finset.univ) => hpc.upper j w A hA)
    rw [← Finset.sum_mul,← Finset.mul_sum,hsum,mul_one,sum_measure_prefix_inter] at hl
    rw [← Finset.sum_mul,← Finset.mul_sum,hsum,mul_one,sum_measure_prefix_inter] at hu
    exact ⟨hl,hu⟩
  constructor
  · apply Measure.le_iff.mpr
    intro A hA
    rw [iterate_map_eq shiftPlus hθ rho j,Measure.map_apply (hθ.iterate j) hA]
    exact (hRaw A hA).1
  · apply Measure.le_iff.mpr
    intro A hA
    rw [iterate_map_eq shiftPlus hθ rho j,Measure.map_apply (hθ.iterate j) hA]
    exact (hRaw A hA).2

variable [TopologicalSpace I] [DiscreteTopology I] [BorelSpace I]

/-- The actual source comparison gives a genuine stationary companion that
is an actual Cesaro weak cluster law and satisfies the source measure bounds. -/
theorem PrefixComparison.exists_stationary_companion
    {rho : Measure (ℕ → I)} [IsProbabilityMeasure rho] {a b : ℝ}
    (hpc : PrefixComparison rho a b) (ha : 0≤a) (hb : 0≤b) :
    ∃ ν : ProbabilityMeasure (ℕ → I),
      MeasurePreserving shiftPlus (ν : Measure (ℕ → I)) (ν : Measure (ℕ → I)) ∧
      ENNReal.ofReal a • rho≤(ν : Measure (ℕ → I)) ∧
      (ν : Measure (ℕ → I))≤ENNReal.ofReal b • rho ∧
      MapClusterPt ν atTop (cesaroProbability shiftPlus continuous_shiftPlus rho) :=
  exists_stationary_companion_of_iterate_bounds rho a b ha hb
    (fun j => (hpc.iterate_bounds j).1) (fun j => (hpc.iterate_bounds j).2)

end HarmonicMeasure.Symbolic
