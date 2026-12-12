module

public import HarmonicMeasure.SelfSimilarEntropy
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section


/-! Section7 finite entropy with the exact zero-weight convention.
Reuses Adomas Baliuka's Mathlib binary-entropy maximum `binEntropy_le_log_two`
(Apache-2.0, pinned Mathlib56a0058...). Gibbs' inequality is derived from the
checked real logarithm tangent inequality. No numerical or native trust. -/
noncomputable section
open scoped BigOperators
namespace HarmonicMeasure.WitnessEntropy
open SelfSimilar
set_option maxHeartbeats 600000
variable {I : Type*} [Fintype I]

def crossEntropyFinite (q p : I → ℝ) : ℝ := ∑i,q i*(-Real.log (p i))

theorem entropyNatural_eq_sum_negMulLog (p : I → ℝ) :
    entropyNatural p=∑i,Real.negMulLog (p i) := by
  unfold entropyNatural Real.negMulLog
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem entropyNatural_le_crossEntropy (p q : I → ℝ)
    (hp : ∀i,0≤p i) (hq : ∀i,0≤q i) (hpsum : ∑i,p i=1) (hqsum : ∑i,q i=1)
    (hSupport : ∀i,p i=0 → q i=0) :
    entropyNatural q≤crossEntropyFinite q p := by
  have hPoint (i : I) : -(q i*Real.log (q i))+q i-p i≤q i*(-Real.log (p i)) := by
    by_cases hq0 : q i=0
    · simp only [hq0,zero_mul,neg_zero,zero_add,zero_sub]
      exact neg_nonpos.mpr (hp i)
    have hqPos : 0<q i := lt_of_le_of_ne (hq i) (Ne.symm hq0)
    have hp0 : p i≠0 := fun h => hq0 (hSupport i h)
    have hpPos : 0<p i := lt_of_le_of_ne (hp i) (Ne.symm hp0)
    have hLog := Real.log_le_sub_one_of_pos (div_pos hpPos hqPos)
    rw [Real.log_div hp0 hq0] at hLog
    have hW := mul_le_mul_of_nonneg_left hLog hqPos.le
    have hEq : q i*(p i/q i)=p i := by field_simp [hq0]
    nlinarith only [hW,hEq]
  have h := Finset.sum_le_sum fun i (_ : i∈Finset.univ) => hPoint i
  simpa only [Finset.sum_sub_distrib,Finset.sum_add_distrib,hpsum,hqsum,
    entropyNatural,crossEntropyFinite,add_sub_cancel_right] using h

theorem negMulLog_subprob_le (x q : ℝ) (hx : 0≤x) (hxq : x≤q) (hq0 : 0≤q) (hq1 : q≤1) :
    Real.negMulLog x≤Real.negMulLog q+q*Real.log 2 := by
  by_cases hqZero : q=0
  · have hxZero : x=0 := le_antisymm (hxq.trans hqZero.le) hx
    simp only [hxZero,hqZero,Real.negMulLog_zero,zero_mul,zero_add,le_refl]
  have hqPos : 0<q := lt_of_le_of_ne hq0 (Ne.symm hqZero)
  let z : ℝ := x/q
  have hz0 : 0≤z := div_nonneg hx hqPos.le
  have hz1 : z≤1 := (div_le_one hqPos).mpr hxq
  have hzEq : z*q=x := div_mul_cancel₀ _ hqZero
  have hQnonneg : 0≤Real.negMulLog q := Real.negMulLog_nonneg hq0 hq1
  have hZbound : Real.negMulLog z≤Real.log 2 := by
    have hBin := Real.binEntropy_le_log_two (p := z)
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub] at hBin
    have hOther : 0≤Real.negMulLog (1-z) := Real.negMulLog_nonneg (by linarith) (by linarith)
    linarith
  have hId : Real.negMulLog x=q*Real.negMulLog z+z*Real.negMulLog q := by
    rw [←hzEq,Real.negMulLog_mul]
  have h1 := mul_le_mul_of_nonneg_left hZbound hq0
  have h2 := mul_le_of_le_one_left hQnonneg hz1
  linarith

theorem entropyNatural_subprob_le (w q : I → ℝ)
    (hw : ∀i,0≤w i) (hq : ∀i,0≤q i) (hwq : ∀i,w i≤q i) (hqsum : ∑i,q i=1) :
    entropyNatural w≤entropyNatural q+Real.log 2 := by
  have hq1 (i : I) : q i≤1 := by
    have h := Finset.single_le_sum (s := Finset.univ) (f := q) (fun j _ => hq j) (Finset.mem_univ i)
    simpa only [hqsum] using h
  rw [entropyNatural_eq_sum_negMulLog,entropyNatural_eq_sum_negMulLog]
  calc
    (∑i,Real.negMulLog (w i))≤∑i,(Real.negMulLog (q i)+q i*Real.log 2) :=
      Finset.sum_le_sum fun i _ => negMulLog_subprob_le (w i) (q i) (hw i) (hwq i) (hq i) (hq1 i)
    _=(∑i,Real.negMulLog (q i))+Real.log 2 := by
      rw [Finset.sum_add_distrib,←Finset.sum_mul,hqsum,one_mul]

theorem witness_entropy_lower_crossEntropy (p q w : I → ℝ)
    (hp : ∀i,0≤p i) (hq : ∀i,0≤q i) (hw : ∀i,0≤w i)
    (hpsum : ∑i,p i=1) (hqsum : ∑i,q i=1)
    (hSupport : ∀i,p i=0 → q i=0) (hwq : ∀i,w i≤q i) :
    entropyNatural w-Real.log 2≤crossEntropyFinite q p := by
  have h1 := entropyNatural_le_crossEntropy p q hp hq hpsum hqsum hSupport
  have h2 := entropyNatural_subprob_le w q hw hq hwq hqsum
  linarith

end HarmonicMeasure.WitnessEntropy
