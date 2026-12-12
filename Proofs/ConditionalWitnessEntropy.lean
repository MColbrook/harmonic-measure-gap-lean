module

public import FiniteWitnessEntropy

@[expose] public section


/-! The exact finite concavity claim at manuscript line769, with all zero
weights retained. It is proved through the checked finite Gibbs inequality
and normalization of the genuine subprobability witness, not assumed as an
entropy principle or replaced by an asymptotic surrogate. -/
noncomputable section
open scoped BigOperators
namespace HarmonicMeasure.WitnessEntropy
open SelfSimilar
set_option maxHeartbeats 600000
variable {I : Type*} [Fintype I]

theorem witness_conditional_term (M x : ℝ) (hM : 0 < M) (hx : 0 ≤ x) :
    x*Real.log (M/x)=M*Real.negMulLog (x/M) := by
  by_cases hx0 : x=0
  · simp only [hx0,div_zero,zero_mul,zero_div,Real.negMulLog_zero,mul_zero]
  rw [Real.log_div hM.ne' hx0,Real.negMulLog,Real.log_div hx0 hM.ne']
  field_simp [hM.ne']
  <;> ring

theorem entropyNatural_dominates_witness_conditional (p w : I → ℝ)
    (hp : ∀i,0 ≤ p i) (hw : ∀i,0 ≤ w i) (hwp : ∀i,w i ≤ p i) (hpsum : ∑i,p i=1) :
    (∑i,w i*Real.log ((∑j,w j)/w i)) ≤ entropyNatural p := by
  let M : ℝ := ∑i,w i
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => hw i
  have hp1 (i : I) : p i ≤ 1 := by
    have h := Finset.single_le_sum (s := Finset.univ) (f := p) (fun j _ => hp j) (Finset.mem_univ i)
    simpa only [hpsum] using h
  have hEntropy : 0 ≤ entropyNatural p := Finset.sum_nonneg fun i _ =>
    neg_nonneg.mpr (Real.mul_log_nonpos (hp i) (hp1 i))
  by_cases hMzero : M=0
  · change (∑i,w i*Real.log (M/w i)) ≤ entropyNatural p
    simpa only [hMzero,zero_div,Real.log_zero,mul_zero,Finset.sum_const_zero] using hEntropy
  have hM : 0 < M := lt_of_le_of_ne hM0 (Ne.symm hMzero)
  let v : I → ℝ := fun i => w i/M
  have hv : ∀i,0 ≤ v i := fun i => div_nonneg (hw i) hM.le
  have hVsum : ∑i,v i=1 := by
    dsimp only [v]
    rw [←Finset.sum_div]
    exact div_self hMzero
  have hSupport : ∀i,p i=0 → v i=0 := by
    intro i hi
    have hw0 : w i=0 := le_antisymm (by simpa only [hi] using hwp i) (hw i)
    simp only [v,hw0,zero_div]
  have hGibbs := entropyNatural_le_crossEntropy p v hp hv hpsum hVsum hSupport
  have hMul := mul_le_mul_of_nonneg_left hGibbs hM.le
  have hNormalize : (∑i,w i*Real.log (M/w i))=M*entropyNatural v := by
    rw [entropyNatural_eq_sum_negMulLog,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact witness_conditional_term M (w i) hM (hw i)
  have hCross : M*crossEntropyFinite v p=∑i,w i*(-Real.log (p i)) := by
    rw [crossEntropyFinite,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [v]
    field_simp [hMzero]
  have hWeight : (∑i,w i*(-Real.log (p i))) ≤ entropyNatural p := by
    unfold entropyNatural
    apply Finset.sum_le_sum
    intro i _
    have hLog : 0 ≤ -Real.log (p i) := neg_nonneg.mpr (Real.log_nonpos (hp i) (hp1 i))
    have h := mul_le_mul_of_nonneg_right (hwp i) hLog
    nlinarith only [h]
  change (∑i,w i*Real.log (M/w i)) ≤ entropyNatural p
  rw [hNormalize]
  exact hMul.trans (hCross ▸ hWeight)

end HarmonicMeasure.WitnessEntropy
