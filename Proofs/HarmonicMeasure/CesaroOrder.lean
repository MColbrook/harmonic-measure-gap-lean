module

public import HarmonicMeasure.CesaroPushforward

@[expose] public section


/-!
# Genuine Cesaro averages preserve measure order bounds

The measures are actual finite sums of iterated pushforwards. These are
measure inequalities on every Borel set, with no weak-limit or invariant-law
premise. The normalization identity is proved, including all n≥0.
-/
noncomputable section
open Filter Set Function MeasureTheory
open scoped NNReal ENNReal Topology
namespace HarmonicMeasure.Symbolic
variable {Y : Type*} [MeasurableSpace Y]

theorem measure_nnreal_smul_mono (c : NNReal) {μ ν : Measure Y} (h : μ≤ν) : c • μ≤c • ν := by
  apply Measure.le_iff.mpr
  intro A hA
  change (c : ℝ≥0∞)*μ A≤(c : ℝ≥0∞)*ν A
  exact mul_le_mul' le_rfl (Measure.le_iff.mp h A hA)

theorem normalized_constant_measure_sum (η : Measure Y) (n : ℕ) :
    ((n+1 : NNReal)⁻¹) • (∑ _j∈Finset.range (n+1),η)=η := by
  ext A hA
  simp [ENNReal.smul_def,Finset.sum_const,nsmul_eq_mul,← mul_assoc,ENNReal.inv_mul_cancel]

theorem cesaroPush_le_of_iterates_le (f : Y → Y) (μ η : Measure Y)
    (h : ∀ j : ℕ,(fun ν : Measure Y => ν.map f)^[j] μ≤η) (n : ℕ) :
    cesaroPush f μ n≤η := by
  calc
    cesaroPush f μ n≤((n+1 : NNReal)⁻¹) • (∑ _j∈Finset.range (n+1),η) := by
      unfold cesaroPush birkhoffAverage birkhoffSum
      simp only [Nat.cast_add,Nat.cast_one,id_eq]
      apply measure_nnreal_smul_mono
      exact Finset.sum_le_sum (fun j _ => h j)
    _ = η := normalized_constant_measure_sum η n

theorem le_cesaroPush_of_le_iterates (f : Y → Y) (μ η : Measure Y)
    (h : ∀ j : ℕ,η≤(fun ν : Measure Y => ν.map f)^[j] μ) (n : ℕ) :
    η≤cesaroPush f μ n := by
  calc
    η=((n+1 : NNReal)⁻¹) • (∑ _j∈Finset.range (n+1),η) :=
      (normalized_constant_measure_sum η n).symm
    _ ≤ cesaroPush f μ n := by
      unfold cesaroPush birkhoffAverage birkhoffSum
      simp only [Nat.cast_add,Nat.cast_one,id_eq]
      apply measure_nnreal_smul_mono
      exact Finset.sum_le_sum (fun j _ => h j)

end HarmonicMeasure.Symbolic

