module

public import GaussianUniformBounds

@[expose] public section


/-! Genuine heat-kernel Frechet derivative domination, uniform over every
closed strictly positive heat-time interval and bounded center region. -/
noncomputable section
open Filter MeasureTheory Metric
open HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology ContDiff
namespace HarmonicMeasure.Annular
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10

theorem heat_kernel_iteratedFDeriv_le (d : ℕ) [NeZero d] (n : ℕ) (hn : n≤3)
    (δ T t : ℝ) (hδ : 0<δ) (hδt : δ≤t) (htT : t≤T) (x : Ambient d) :
    ‖iteratedFDeriv ℝ n (Heat.kernel d t) x‖≤
      ((4*Real.pi*δ)^(-(d : ℝ)/2)*(6*(1+2*(1/(4*δ)))^3))*
        (1+‖x‖)^3*Real.exp (-(1/(4*T))*‖x‖^2) := by
  have ht : 0<t := hδ.trans_le hδt
  have hT : 0<T := ht.trans_le htT
  let a : ℝ := 1/(4*T)
  let b : ℝ := 1/(4*t)
  let B : ℝ := 1/(4*δ)
  let A : ℝ := (4*Real.pi*t)^(-(d : ℝ)/2)
  have hA : 0≤A := by dsimp only [A];positivity
  have hAle : A≤(4*Real.pi*δ)^(-(d : ℝ)/2) := by
    apply Real.rpow_le_rpow_of_nonpos (by positivity)
      (mul_le_mul_of_nonneg_left hδt (by positivity))
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) (by norm_num)
  have hab : a≤b := one_div_le_one_div_of_le (by positivity : 0<4*t) (by nlinarith : 4*t≤4*T)
  have hbB : b≤B := one_div_le_one_div_of_le (by positivity : 0<4*δ) (by nlinarith : 4*δ≤4*t)
  have hG := gaussian_iteratedFDeriv_uniform_le n hn a b B (by dsimp only [a];positivity) hab hbB x
  have hF : ContDiff ℝ ∞ (fun z : Ambient d => Real.exp (-b*‖z‖^2)) :=
    (negativeQuadratic_contDiff (E := Ambient d) b).exp
  have heq : Heat.kernel d t=(fun z : Ambient d => A • Real.exp (-b*‖z‖^2)) := by
    funext z
    simp only [Heat.kernel,smul_eq_mul,A,b]
    congr 2
    ring
  rw [heq,iteratedFDeriv_const_smul_apply'
    (hF.of_le (by simp : (n : WithTop ℕ∞)≤(∞ : WithTop ℕ∞))).contDiffAt,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg hA]
  calc
    A*‖iteratedFDeriv ℝ n (fun z : Ambient d => Real.exp (-b*‖z‖^2)) x‖≤
        A*((6*(1+2*B)^3)*(1+‖x‖)^3*Real.exp (-a*‖x‖^2)) :=
      mul_le_mul_of_nonneg_left hG hA
    _≤(4*Real.pi*δ)^(-(d : ℝ)/2)*
        ((6*(1+2*B)^3)*(1+‖x‖)^3*Real.exp (-a*‖x‖^2)) := by gcongr
    _=_ := by dsimp only [a,B];ring

theorem heat_kernel_shifted_iteratedFDeriv_le (d : ℕ) [NeZero d] (n : ℕ) (hn : n≤3)
    (δ T t R : ℝ) (hδ : 0<δ) (hδt : δ≤t) (htT : t≤T) (hR : 0≤R)
    (x y : Ambient d) (hx : ‖x‖≤R) :
    ‖iteratedFDeriv ℝ n (Heat.kernel d t) (x-y)‖≤
      (((4*Real.pi*δ)^(-(d : ℝ)/2)*(6*(1+2*(1/(4*δ)))^3))*
        ((1+R)^3*Real.exp ((1/(4*T))*R^2)))*
          ((1+‖y‖)^3*Real.exp (-(1/(8*T))*‖y‖^2)) := by
  have hT : 0<T := hδ.trans_le (hδt.trans htT)
  have h := heat_kernel_iteratedFDeriv_le d n hn δ T t hδ hδt htT (x-y)
  have hs := polynomial_gaussian_shift_le 3 (1/(4*T)) R (by positivity) hR x y hx
  calc
    ‖iteratedFDeriv ℝ n (Heat.kernel d t) (x-y)‖≤
        ((4*Real.pi*δ)^(-(d : ℝ)/2)*(6*(1+2*(1/(4*δ)))^3))*
          ((1+‖x-y‖)^3*Real.exp (-(1/(4*T))*‖x-y‖^2)) := by simpa only [mul_assoc] using h
    _≤((4*Real.pi*δ)^(-(d : ℝ)/2)*(6*(1+2*(1/(4*δ)))^3))*
        (((1+R)^3*Real.exp ((1/(4*T))*R^2))*(1+‖y‖)^3*
          Real.exp (-((1/(4*T))/2)*‖y‖^2)) := mul_le_mul_of_nonneg_left hs (by positivity)
    _=_ := by ring_nf

end HarmonicMeasure.Annular
