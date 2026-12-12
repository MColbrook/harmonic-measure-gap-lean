module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section


/-!
# Finite entropy bounds used in the self-similar dimension argument

The zero-weight convention is literal 0*log0=0. All displayed source logarithms
are base two. These finite-distribution inequalities do not assume or assert
the Shannon--McMillan--Breiman theorem or exact dimensionality.
-/
noncomputable section
open scoped BigOperators
namespace HarmonicMeasure.SelfSimilar
variable {I : Type*} [Fintype I]

def entropyNatural (p : I → ℝ) : ℝ := ∑ i, -(p i * Real.log (p i))
def entropyTwo (p : I → ℝ) : ℝ := entropyNatural p / Real.log 2

def meanLogContractionTwo (p r : I → ℝ) : ℝ :=
  ∑ i, p i * (-Real.log (r i) / Real.log 2)

theorem entropyNatural_lower_of_sandwich (p q : I → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hpsum : ∑ i, p i = 1) (hqsum : ∑ i, q i = 1)
    (hlo : ∀ i, (1-ε)*p i ≤ q i) (hhi : ∀ i, q i ≤ (1+ε)*p i) :
    (1-ε)*entropyNatural p - Real.log (1+ε) ≤ entropyNatural q := by
  have hc : 0 < 1+ε := by linarith
  have hple (i : I) : p i ≤ 1 := by
    have h := Finset.single_le_sum (s := Finset.univ) (f := p)
      (fun j _ => hp j) (Finset.mem_univ i)
    simpa only [hpsum] using h
  have hterm (i : I) : (1-ε)*(-(p i*Real.log (p i))) - q i*Real.log (1+ε)
      ≤ -(q i*Real.log (q i)) := by
    by_cases hp0 : p i = 0
    · have hq0 : q i = 0 := le_antisymm (by simpa only [hp0, mul_zero] using hhi i) (hq i)
      simp only [hp0, hq0, zero_mul, mul_zero, neg_zero, sub_zero, le_refl]
    have hpPos : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm hp0)
    have hlp : Real.log (p i) ≤ 0 := Real.log_nonpos (hp i) (hple i)
    have hweight := mul_le_mul_of_nonneg_right (hlo i) (neg_nonneg.mpr hlp)
    by_cases hq0 : q i = 0
    · rw [hq0, zero_mul] at hweight
      simp only [hq0, zero_mul, mul_zero, neg_zero, sub_zero]
      nlinarith [hweight]
    have hqPos : 0 < q i := lt_of_le_of_ne (hq i) (Ne.symm hq0)
    have hlog := Real.log_le_log hqPos (hhi i)
    rw [Real.log_mul hc.ne' hp0] at hlog
    have hlogWeight := mul_le_mul_of_nonneg_left hlog (hq i)
    nlinarith [hweight, hlogWeight]
  calc
    (1-ε)*entropyNatural p - Real.log (1+ε) =
        ∑ i, ((1-ε)*(-(p i*Real.log (p i))) - q i*Real.log (1+ε)) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hqsum, one_mul]
      rfl
    _ ≤ entropyNatural q := Finset.sum_le_sum (fun i _ => hterm i)

/-- The literal base-two conditional entropy bound at manuscript line784. -/
theorem entropyTwo_lower_of_sandwich (p q : I → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hpsum : ∑ i, p i = 1) (hqsum : ∑ i, q i = 1)
    (hlo : ∀ i, (1-ε)*p i ≤ q i) (hhi : ∀ i, q i ≤ (1+ε)*p i) :
    (1-ε)*entropyTwo p - Real.log (1+ε)/Real.log 2 ≤ entropyTwo q := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := div_le_div_of_nonneg_right
    (entropyNatural_lower_of_sandwich p q ε hε hp hq hpsum hqsum hlo hhi) h2.le
  convert h using 1 <;> unfold entropyTwo <;> ring

/-- The literal mean logarithmic contraction upper bound, with variable ratios. -/
theorem meanLogContractionTwo_upper_of_bound (p q r : I → ℝ) (ε : ℝ)
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i ≤ 1)
    (hhi : ∀ i, q i ≤ (1+ε)*p i) :
    meanLogContractionTwo q r ≤ (1+ε)*meanLogContractionTwo p r := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL (i : I) : 0 ≤ -Real.log (r i)/Real.log 2 :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos (hr0 i).le (hr1 i))) h2.le
  calc
    meanLogContractionTwo q r ≤
        ∑ i, ((1+ε)*p i)*(-Real.log (r i)/Real.log 2) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hhi i) (hL i))
    _ = (1+ε)*meanLogContractionTwo p r := by
      rw [meanLogContractionTwo, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

end HarmonicMeasure.SelfSimilar
