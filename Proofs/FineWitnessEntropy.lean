module

public import FiniteWitnessEntropy

@[expose] public section


/-! Fine-site entropy from the actual Frostman witness mass bound and the
literal band-width control. Zero masses and mass outside the fine set are
retained; no desired entropy or dimension estimate is an input. -/
noncomputable section
open scoped BigOperators
namespace HarmonicMeasure.WitnessEntropy
open SelfSimilar
set_option maxHeartbeats 600000
variable {I : Type*} [Fintype I]

theorem entropyNatural_lower_of_fine_bounds
    (w scale ell : I → ℝ) (fine : Finset I) (s C bandwidth : ℝ)
    (hw : ∀i,0≤w i) (hSum : ∑i,w i≤1) (hs : 0≤s) (hC : 0<C) (hBand : 0≤bandwidth)
    (hScale : ∀i∈fine,0<scale i)
    (hMass : ∀i∈fine,w i≤C*(scale i)^s)
    (hScaleLog : ∀i∈fine,ell i-bandwidth≤-Real.log (scale i)) :
    s*(fine.sum (fun i => w i*ell i))-s*bandwidth-|Real.log C|≤entropyNatural w := by
  have hw1 (i : I) : w i≤1 := by
    have h := Finset.single_le_sum (s := Finset.univ) (f := w) (fun j _ => hw j) (Finset.mem_univ i)
    exact h.trans hSum
  have hEntNonneg (i : I) : 0≤-(w i*Real.log (w i)) :=
    neg_nonneg.mpr (Real.mul_log_nonpos (hw i) (hw1 i))
  let A : ℝ := s*bandwidth+|Real.log C|
  have hA : 0≤A := by dsimp only [A];positivity
  have hPoint (i : I) (hi : i∈fine) : s*(w i*ell i)-A*w i≤-(w i*Real.log (w i)) := by
    by_cases hw0 : w i=0
    · simp only [hw0,zero_mul,mul_zero,sub_zero,neg_zero,le_refl]
    have hwPos : 0<w i := lt_of_le_of_ne (hw i) (Ne.symm hw0)
    have hPow : 0<(scale i)^s := Real.rpow_pos_of_pos (hScale i hi) s
    have hLog := Real.log_le_log hwPos (hMass i hi)
    rw [Real.log_mul hC.ne' hPow.ne',Real.log_rpow (hScale i hi) s] at hLog
    have hScaleW := mul_le_mul_of_nonneg_left (hScaleLog i hi) hs
    have hLogBound : Real.log (w i)≤Real.log C+s*(-ell i+bandwidth) := by linarith
    have hWeight := mul_le_mul_of_nonneg_left hLogBound (hw i)
    have hAbs := mul_le_mul_of_nonneg_right (le_abs_self (Real.log C)) (hw i)
    dsimp only [A]
    nlinarith only [hWeight,hAbs]
  have hFineMass : fine.sum w≤1 := by
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ fine)
      (fun i _ _ => hw i)).trans hSum
  have hFineEntropy : fine.sum (fun i => -(w i*Real.log (w i)))≤entropyNatural w := by
    unfold entropyNatural
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ fine) (fun i _ _ => hEntNonneg i)
  calc
    s*(fine.sum (fun i => w i*ell i))-s*bandwidth-|Real.log C|=
        s*(fine.sum (fun i => w i*ell i))-A := by dsimp only [A];ring
    _≤s*(fine.sum (fun i => w i*ell i))-A*(fine.sum w) :=
      sub_le_sub_left (mul_le_of_le_one_right hA hFineMass) _
    _=fine.sum (fun i => s*(w i*ell i)-A*w i) := by
      rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum]
    _≤fine.sum (fun i => -(w i*Real.log (w i))) := Finset.sum_le_sum hPoint
    _≤entropyNatural w := hFineEntropy

end HarmonicMeasure.WitnessEntropy
