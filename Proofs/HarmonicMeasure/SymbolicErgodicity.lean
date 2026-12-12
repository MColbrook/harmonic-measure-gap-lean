module

public import HarmonicMeasure.PrefixAlgebra

@[expose] public section


/-!
# Genuine ergodicity from the prefix/tail lower comparison

This is the actual measure argument of manuscript line782. Its generating-
algebra completion also follows the attributed Gibbs-measure ergodicity proof
in sascha2718/lean-fractal-geometry, revision
2f3f2589cf364811ba240b2195a583cd2228f870 (Apache-2.0),
BoxLike/Bowen/Ergodic.lean, IsGibbsPotential.ergodic.
No ergodicity or zero-one conclusion is assumed.
-/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Symbolic
open FractalGeometry
variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

theorem ergodic_of_prefix_tail_lower {ν : Measure (ℕ → I)} [IsProbabilityMeasure ν]
    (hinv : MeasurePreserving shiftPlus ν ν) (c : NNReal) (hc : 0<c)
    (hqb : ∀ (n : ℕ) (w : Fin n → I) (D : Set (ℕ → I)),MeasurableSet D →
      (c : ℝ≥0∞)*ν (futureCylinder w)*ν D ≤
        ν (futureCylinder w ∩ shiftPlus^[n] ⁻¹' D)) :
    Ergodic shiftPlus ν := by
  apply Ergodic.of_preimage_eq hinv
  intro E hE hEinv
  rw [eventuallyEmptyOrUniv_iff',ae_eq_empty,ae_eq_univ]
  by_cases hE0 : ν E=0
  · exact Or.inl hE0
  right
  have hIter : ∀ n : ℕ,shiftPlus^[n] ⁻¹' E=E := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      calc
        shiftPlus^[n+1] ⁻¹' E=shiftPlus ⁻¹' (shiftPlus^[n] ⁻¹' E) := by
          ext x
          simp only [mem_preimage,Function.iterate_succ_apply]
        _ = E := by rw [ih,hEinv]
  let a : ℝ≥0∞ := (c : ℝ≥0∞)*ν E
  have hc0 : (c : ℝ≥0∞)≠0 := by exact_mod_cast hc.ne'
  have ha0 : a≠0 := mul_ne_zero hc0 hE0
  have haTop : a≠∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top ν E)
  have hK : a⁻¹≠∞ := ENNReal.inv_ne_top.mpr ha0
  have hcy : ∀ (n : ℕ) (w : Fin n → I),
      ν (futureCylinder w)≤a⁻¹*ν.restrict E (futureCylinder w) := by
    intro n w
    have hb := hqb n w E hE
    rw [hIter n] at hb
    have hb' : a*ν (futureCylinder w)≤ν.restrict E (futureCylinder w) := by
      rw [Measure.restrict_apply (measurableSet_futureCylinder w)]
      convert hb using 1 <;> dsimp [a] <;> ring
    have hm := mul_le_mul' (le_refl a⁻¹) hb'
    rw [← mul_assoc,ENNReal.inv_mul_cancel ha0 haTop,one_mul] at hm
    exact hm
  have hle : ν≤a⁻¹ • ν.restrict E := le_of_futureCylinder_le hK hcy
  have hzero := Measure.le_iff.mp hle Eᶜ hE.compl
  rw [Measure.smul_apply,Measure.restrict_apply hE.compl,compl_inter_self,
    measure_empty,smul_zero] at hzero
  exact le_antisymm hzero zero_le

end HarmonicMeasure.Symbolic
