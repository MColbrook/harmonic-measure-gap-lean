module

public import HarmonicMeasure.PrefixConcatenation

@[expose] public section


/-! Actual event-mass comparisons survive genuine finite Cesaro averaging.
Both sides are linear in the actual averaged measure; no conditional law
or normalization premise is substituted for the finite-sum calculation. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Symbolic
variable {Y : Type*} [MeasurableSpace Y]

theorem cesaroPush_apply (f : Y → Y) (μ : Measure Y) (A : Set Y) (n : ℕ) :
    cesaroPush f μ n A = (((n+1 : NNReal)⁻¹ : NNReal) : ℝ≥0∞)*
      ∑ j∈Finset.range (n+1),((fun ν : Measure Y => ν.map f)^[j] μ) A := by
  simp [cesaroPush,birkhoffAverage,birkhoffSum,ENNReal.smul_def]

theorem cesaro_event_lower (f : Y → Y) (μ : Measure Y) (A E : Set Y) (c : ℝ≥0∞)
    (h : ∀ j : ℕ,c*((fun ν : Measure Y => ν.map f)^[j] μ) A≤
      ((fun ν : Measure Y => ν.map f)^[j] μ) E) (n : ℕ) :
    c*cesaroPush f μ n A≤cesaroPush f μ n E := by
  rw [cesaroPush_apply,cesaroPush_apply]
  let k : ℝ≥0∞ := (((n+1 : NNReal)⁻¹ : NNReal) : ℝ≥0∞)
  change c*(k*∑ j∈Finset.range (n+1),((fun ν : Measure Y => ν.map f)^[j] μ) A)≤
    k*∑ j∈Finset.range (n+1),((fun ν : Measure Y => ν.map f)^[j] μ) E
  calc
    _ = k*(∑ j∈Finset.range (n+1),c*((fun ν : Measure Y => ν.map f)^[j] μ) A) := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ _ := mul_le_mul' le_rfl (Finset.sum_le_sum (fun j _ => h j))

theorem cesaro_event_upper (f : Y → Y) (μ : Measure Y) (A E : Set Y) (c : ℝ≥0∞)
    (h : ∀ j : ℕ,((fun ν : Measure Y => ν.map f)^[j] μ) E≤
      c*((fun ν : Measure Y => ν.map f)^[j] μ) A) (n : ℕ) :
    cesaroPush f μ n E≤c*cesaroPush f μ n A := by
  rw [cesaroPush_apply,cesaroPush_apply]
  let k : ℝ≥0∞ := (((n+1 : NNReal)⁻¹ : NNReal) : ℝ≥0∞)
  change (k*∑ j∈Finset.range (n+1),((fun ν : Measure Y => ν.map f)^[j] μ) E)≤
    c*(k*∑ j∈Finset.range (n+1),((fun ν : Measure Y => ν.map f)^[j] μ) A)
  calc
    _ ≤ k*(∑ j∈Finset.range (n+1),c*((fun ν : Measure Y => ν.map f)^[j] μ) A) :=
      mul_le_mul' le_rfl (Finset.sum_le_sum (fun j _ => h j))
    _ = _ := by rw [← Finset.mul_sum];ring

open FractalGeometry
variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

theorem PrefixComparison.cesaro_prefix_tail_bounds
    {rho : Measure (ℕ → I)} [IsProbabilityMeasure rho] {a b : ℝ}
    (hpc : PrefixComparison rho a b) (N n : ℕ) (w : Fin n → I)
    (D : Set (ℕ → I)) (hD : MeasurableSet D) :
    let μ := cesaroPush shiftPlus rho N
    ENNReal.ofReal a*μ (futureCylinder w)*rho D≤μ (futureCylinder w ∩ shiftPlus^[n] ⁻¹' D) ∧
      μ (futureCylinder w ∩ shiftPlus^[n] ⁻¹' D)≤ENNReal.ofReal b*μ (futureCylinder w)*rho D := by
  constructor
  · have hl := cesaro_event_lower shiftPlus rho (futureCylinder w)
      (futureCylinder w ∩ shiftPlus^[n] ⁻¹' D) (ENNReal.ofReal a*rho D)
      (fun j => by convert (hpc.iterated_prefix_tail_bounds j n w D hD).1 using 1 <;> ring) N
    convert hl using 1 <;> ring
  · have hu := cesaro_event_upper shiftPlus rho (futureCylinder w)
      (futureCylinder w ∩ shiftPlus^[n] ⁻¹' D) (ENNReal.ofReal b*rho D)
      (fun j => by convert (hpc.iterated_prefix_tail_bounds j n w D hD).2 using 1 <;> ring) N
    convert hu using 1 <;> ring

end HarmonicMeasure.Symbolic
