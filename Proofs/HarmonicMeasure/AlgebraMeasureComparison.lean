module

public import HarmonicMeasure.OneSidedSMB

@[expose] public section


/-!
# Comparison of genuine finite measures on a generating set algebra

The approximation and ENNReal error-cancellation proof is reused and generalized
from sascha2718/lean-fractal-geometry, revision
2f3f2589cf364811ba240b2195a583cd2228f870, Apache-2.0,
FractalGeometry/Pressure/GibbsUniqueness.lean, le_of_cylinder_le.
Its original source SHA256 is 1f69901676c9c7979ac200207750c2245d8144c2b13cb4637664bbe0c4e6462a.
Only the finite-alphabet window algebra is abstracted to a supplied genuine
set algebra generating the actual measurable space. No measure inequality
on arbitrary Borel sets is assumed.
-/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal symmDiff
namespace HarmonicMeasure.Symbolic
variable {Y : Type*} [MeasurableSpace Y] {ν ν' : Measure Y}
variable [IsFiniteMeasure ν] [IsFiniteMeasure ν']

theorem measure_le_of_generating_algebra (C : Set (Set Y))
    (hCalg : IsSetAlgebra C)
    (hgen : MeasurableSpace.generateFrom C=(inferInstance : MeasurableSpace Y))
    {K : ℝ≥0∞} (hK : K≠∞) (hbound : ∀ S∈C, ν' S≤K*ν S) : ν'≤K • ν := by
  apply Measure.le_iff.mpr
  intro A hA
  change ν' A≤K*ν A
  classical
  have hdense := Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite (ν + ν')
    hCalg hgen.symm
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hδ : (0 : ℝ) < ε / (K.toReal + 1) := div_pos hε (by positivity)
  obtain ⟨S, hS, hAS⟩ := hdense.approx A hA (measure_ne_top _ _) (ε / (K.toReal + 1)) hδ
  have hSm : MeasurableSet S := hdense.measurable S hS
  have hsymm : (ν + ν') (A ∆ S) = ν (A ∆ S) + ν' (A ∆ S) := rfl
  have h1 : ν' A ≤ ν' S + ν' (A ∆ S) := by
    calc ν' A ≤ ν' (S ∪ A ∆ S) := measure_mono fun x hx => by
          by_cases hxS : x ∈ S
          · exact Or.inl hxS
          · exact Or.inr (Or.inl ⟨hx, hxS⟩)
      _ ≤ ν' S + ν' (A ∆ S) := measure_union_le _ _
  have h2 : ν S ≤ ν A + ν (A ∆ S) := by
    calc ν S ≤ ν (A ∪ A ∆ S) := measure_mono fun x hx => by
          by_cases hxA : x ∈ A
          · exact Or.inl hxA
          · exact Or.inr (Or.inr ⟨hx, hxA⟩)
      _ ≤ ν A + ν (A ∆ S) := measure_union_le _ _
  have hsmall : (K + 1) * ((ν + ν') (A ∆ S)) ≤ ε := by
    have hlt := hAS.le
    calc (K + 1) * ((ν + ν') (A ∆ S)) ≤ (K + 1) * ENNReal.ofReal (ε / (K.toReal + 1)) :=
          mul_le_mul_right hlt _
      _ = ENNReal.ofReal ((K.toReal + 1) * (ε / (K.toReal + 1))) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add ENNReal.toReal_nonneg
            zero_le_one, ENNReal.ofReal_toReal hK, ENNReal.ofReal_one]
      _ = ε := by
          rw [mul_div_cancel₀ _ (by positivity : K.toReal + 1 ≠ 0)]
          exact ENNReal.ofReal_coe_nnreal
  rw [hsymm] at hsmall
  set x := ν (A ∆ S)
  set y := ν' (A ∆ S)
  have hmid : K * x + y ≤ (K + 1) * (x + y) := by
    calc K * x + y ≤ K * x + ((K * y + x) + y) := add_le_add le_rfl (le_add_left le_rfl)
      _ = (K + 1) * (x + y) := by ring
  calc ν' A ≤ ν' S + y := h1
    _ ≤ K * ν S + y := add_le_add (hbound S hS) le_rfl
    _ ≤ K * (ν A + x) + y := add_le_add (mul_le_mul' le_rfl h2) le_rfl
    _ = K * ν A + (K * x + y) := by rw [mul_add, add_assoc]
    _ ≤ K * ν A + (K + 1) * (x + y) := add_le_add le_rfl hmid
    _ ≤ K * ν A + ε := add_le_add le_rfl hsmall

end HarmonicMeasure.Symbolic
