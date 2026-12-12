module

public import GaussianDerivativeBounds
public import GaussianHeatConvolution

@[expose] public section


/-! Uniform integrable Gaussian derivative envelopes on bounded heat-time
intervals and compact spatial regions. Actual Frechet derivatives appear in
the statement; there is no abstract derivative-bound premise. -/
noncomputable section
open Filter MeasureTheory
open scoped ENNReal NNReal Topology ContDiff
namespace HarmonicMeasure.Annular
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]

theorem gaussian_iteratedFDeriv_uniform_le (n : ℕ) (hn : n≤3)
    (a b B : ℝ) (ha : 0<a) (hab : a≤b) (hbB : b≤B) (x : E) :
    ‖iteratedFDeriv ℝ n (fun z : E => Real.exp (-b*‖z‖^2)) x‖≤
      (6*(1+2*B)^3)*(1+‖x‖)^3*Real.exp (-a*‖x‖^2) := by
  have hb : 0≤b := ha.le.trans hab
  have hB : 0≤B := hb.trans hbB
  have hfac : (n.factorial : ℝ)≤6 := by interval_cases n <;> norm_num
  let D : ℝ := 1+2*b*(1+‖x‖)
  have hDone : 1≤D := by dsimp only [D];nlinarith [mul_nonneg hb (norm_nonneg x)]
  have hDle : D≤(1+2*B)*(1+‖x‖) := by
    dsimp only [D]
    have h := mul_le_mul_of_nonneg_right hbB (show 0≤1+‖x‖ by positivity)
    nlinarith [norm_nonneg x]
  have hpow : D^n≤((1+2*B)*(1+‖x‖))^3 :=
    (pow_le_pow_right₀ hDone hn).trans (pow_le_pow_left₀ (by linarith) hDle 3)
  have hexp : Real.exp (-b*‖x‖^2)≤Real.exp (-a*‖x‖^2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hab (sq_nonneg ‖x‖)]
  calc
    ‖iteratedFDeriv ℝ n (fun z : E => Real.exp (-b*‖z‖^2)) x‖≤
        (n.factorial : ℝ)*Real.exp (-b*‖x‖^2)*D^n := gaussian_iteratedFDeriv_le n hn b hb x
    _≤6*Real.exp (-a*‖x‖^2)*(((1+2*B)*(1+‖x‖))^3) := by gcongr
    _=(6*(1+2*B)^3)*(1+‖x‖)^3*Real.exp (-a*‖x‖^2) := by rw [mul_pow];ring

theorem polynomial_gaussian_shift_le (P : ℕ) (b R : ℝ) (hb : 0≤b) (hR : 0≤R)
    (x y : E) (hx : ‖x‖≤R) :
    (1+‖x-y‖)^P*Real.exp (-b*‖x-y‖^2)≤
      ((1+R)^P*Real.exp (b*R^2))*(1+‖y‖)^P*Real.exp (-(b/2)*‖y‖^2) := by
  have ht : ‖y‖≤R+‖x-y‖ := by
    have h := norm_sub_le x (x-y)
    have he : x-(x-y)=y := by abel
    rw [he] at h
    linarith
  have hsq : ‖y‖^2≤2*R^2+2*‖x-y‖^2 := by
    have hs := pow_le_pow_left₀ (norm_nonneg y) ht 2
    nlinarith [sq_nonneg (R-‖x-y‖)]
  have hExp : Real.exp (-b*‖x-y‖^2)≤Real.exp (b*R^2)*Real.exp (-(b/2)*‖y‖^2) := by
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hsq hb]
  have hPoly : (1+‖x-y‖)^P≤((1+R)*(1+‖y‖))^P := by
    apply pow_le_pow_left₀ (by positivity)
    exact (one_add_norm_sub_le x y).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  calc
    (1+‖x-y‖)^P*Real.exp (-b*‖x-y‖^2)≤
        ((1+R)*(1+‖y‖))^P*(Real.exp (b*R^2)*Real.exp (-(b/2)*‖y‖^2)) := by gcongr
    _=((1+R)^P*Real.exp (b*R^2))*(1+‖y‖)^P*Real.exp (-(b/2)*‖y‖^2) := by
      rw [mul_pow];ring

end HarmonicMeasure.Annular
