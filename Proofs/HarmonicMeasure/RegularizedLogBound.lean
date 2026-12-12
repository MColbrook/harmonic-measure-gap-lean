module

public import HarmonicMeasure.RegularizedLogGradient
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section


/-! A compact-uniform majorant for the genuine logarithmic boundary field.
The zero-gradient convention is included, rather than discarded. -/
noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.Reduction
open scoped Topology ContDiff InnerProductSpace
namespace HarmonicMeasure.Contact
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem regularized_log_scalar_bound {g M ε : ℝ}
    (hg : 0 ≤ g) (hM : 1 ≤ M) (hgM : g ≤ M) (hε : 0<ε) (hε1 : ε≤1) :
    |(1/2 : ℝ)*Real.log (g^2+ε^2)| * g ≤
      |g*Real.log g|+g*|Real.log (M+1)| := by
  by_cases hg0 : g=0
  · simp [hg0]
  have hgp : 0<g := lt_of_le_of_ne hg (Ne.symm hg0)
  have hq : 0<g^2+ε^2 := by positivity
  have hlo : Real.log g ≤ (1/2 : ℝ)*Real.log (g^2+ε^2) := by
    have hl := Real.log_le_log (sq_pos_of_pos hgp) (show g^2≤g^2+ε^2 by nlinarith [sq_nonneg ε])
    rw [Real.log_pow] at hl
    norm_num at hl
    linarith
  have hhi : (1/2 : ℝ)*Real.log (g^2+ε^2) ≤ Real.log (M+1) := by
    have hgs := mul_self_le_mul_self hg hgM
    have hes := mul_self_le_mul_self hε.le hε1
    have hle : g^2+ε^2≤(M+1)^2 := by nlinarith
    have hl := Real.log_le_log hq hle
    rw [Real.log_pow] at hl
    norm_num at hl
    linarith
  have ha : |(1/2 : ℝ)*Real.log (g^2+ε^2)| ≤ |Real.log g|+|Real.log (M+1)| := by
    apply abs_le.mpr
    constructor
    · linarith [neg_abs_le (Real.log g),abs_nonneg (Real.log (M+1))]
    · linarith [le_abs_self (Real.log (M+1)),abs_nonneg (Real.log g)]
  calc
    _ ≤ (|Real.log g|+|Real.log (M+1)|)*g := mul_le_mul_of_nonneg_right ha hg
    _ = _ := by rw [abs_mul,abs_of_nonneg hg]; ring

theorem regularized_log_inner_bound {M ε : ℝ} (a b : E)
    (hM : 1≤M) (ha : ‖a‖≤M) (hε : 0<ε) (hε1 : ε≤1) :
    |regularizedLogNorm ε a*inner ℝ a b| ≤
      (|‖a‖*Real.log ‖a‖|+‖a‖*|Real.log (M+1)|)*‖b‖ := by
  calc
    _ = |regularizedLogNorm ε a| * |inner ℝ a b| := abs_mul _ _
    _ ≤ |regularizedLogNorm ε a| * (‖a‖*‖b‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm a b) (abs_nonneg _)
    _ = (|regularizedLogNorm ε a| * ‖a‖)*‖b‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (regularized_log_scalar_bound (norm_nonneg a) hM ha hε hε1) (norm_nonneg b)

/-- The actual boundary factor converges even at critical points: its inner
product factor vanishes there. -/
theorem regularized_log_inner_tendsto (a b : E) :
    Tendsto (fun ε : ℝ => regularizedLogNorm ε a*inner ℝ a b) (𝓝 0)
      (𝓝 (Real.log ‖a‖*inner ℝ a b)) := by
  by_cases ha : a=0
  · simp [ha]
  have hn : ‖a‖^2≠0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  have hc : ContinuousAt (fun ε : ℝ => (1/2 : ℝ)*Real.log (‖a‖^2+ε^2)) 0 :=
    continuousAt_const.mul ((continuousAt_const.add (continuousAt_id.pow 2)).log (by simpa using hn))
  have heq : (1/2 : ℝ)*Real.log (‖a‖^2+(0 : ℝ)^2)=Real.log ‖a‖ := by
    rw [zero_pow (by norm_num : (2 : ℕ)≠0),add_zero,Real.log_pow]
    ring
  simpa only [regularizedLogNorm,heq] using hc.tendsto.mul_const (inner ℝ a b)


/-- A polynomial majorant independent of the regularization and of an upper
bound for g, as used in the paper's cutoff boundary estimate. -/
theorem abs_mul_log_le_sq_add_one {g : ℝ} (hg : 0≤g) :
    |g*Real.log g| ≤ 1+g^2 := by
  apply abs_le.mpr
  constructor
  · linarith [Real.self_sub_one_le_mul_log hg,sq_nonneg g]
  · by_cases hg0 : g=0
    · simp [hg0]
    have hp : 0<g := lt_of_le_of_ne hg (Ne.symm hg0)
    have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp) hg
    nlinarith

theorem regularized_log_scalar_global_bound {g ε : ℝ}
    (hg : 0≤g) (hε : 0<ε) (hε1 : ε≤1) :
    |(1/2 : ℝ)*Real.log (g^2+ε^2)| * g ≤ 3*(1+g^2) := by
  have hb := regularized_log_scalar_bound hg (show 1≤g+1 by linarith)
    (show g≤g+1 by linarith) hε hε1
  have hlog0 : 0≤Real.log (g+1+1) := Real.log_nonneg (by linarith)
  have hlog : |Real.log (g+1+1)|≤g+1 := by
    rw [abs_of_nonneg hlog0]
    have hh := Real.log_le_sub_one_of_pos (show 0<g+1+1 by linarith)
    linarith
  have hm := mul_le_mul_of_nonneg_left hlog hg
  have hbase := abs_mul_log_le_sq_add_one hg
  nlinarith [sq_nonneg (g-1)]

theorem regularized_log_inner_global_bound {ε : ℝ} (a b : E)
    (hε : 0<ε) (hε1 : ε≤1) :
    |regularizedLogNorm ε a*inner ℝ a b| ≤ 3*(1+‖a‖^2)*‖b‖ := by
  calc
    _ = |regularizedLogNorm ε a| * |inner ℝ a b| := abs_mul _ _
    _ ≤ |regularizedLogNorm ε a| * (‖a‖*‖b‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm a b) (abs_nonneg _)
    _ = (|regularizedLogNorm ε a| * ‖a‖)*‖b‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (regularized_log_scalar_global_bound (norm_nonneg a) hε hε1) (norm_nonneg b)


end HarmonicMeasure.Contact
