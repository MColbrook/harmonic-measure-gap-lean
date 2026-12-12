module

public import HeatKernelDerivativeEnvelope
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section


/-! Small-time off-diagonal Gaussian derivative bounds. The single scalar
coefficient tends to zero faster than its inverse powers, while the spatial
Gaussian-polynomial factor is genuinely integrable. -/
noncomputable section
open Filter MeasureTheory
open HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology ContDiff
namespace HarmonicMeasure.Annular
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10

def smallTimeTailCoefficient (d : ℕ) (r t : ℝ) : ℝ :=
  48*(4*Real.pi)^(-(d : ℝ)/2)*(1/t)^(d+3)*Real.exp (-r^2/(8*t))

theorem heat_prefactor_small_time_le (d : ℕ) (t : ℝ) (ht : 0<t) (ht1 : t≤1) :
    (4*Real.pi*t)^(-(d : ℝ)/2)≤(4*Real.pi)^(-(d : ℝ)/2)*(1/t)^d := by
  have hd : (0 : ℝ)≤d := Nat.cast_nonneg d
  rw [Real.mul_rpow (by positivity : 0≤4*Real.pi) ht.le]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    t^(-(d : ℝ)/2)≤t^(-(d : ℝ)) := Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
    _=(1/t)^d := by rw [Real.rpow_neg ht.le,Real.rpow_natCast,one_div,inv_pow]

theorem heat_kernel_off_diagonal_derivative_le (d : ℕ) [NeZero d]
    (n : ℕ) (hn : n≤3) (r t : ℝ) (hr : 0≤r) (ht : 0<t) (ht1 : t≤1)
    (z : Ambient d) (hz : r≤‖z‖) :
    ‖iteratedFDeriv ℝ n (Heat.kernel d t) z‖≤
      smallTimeTailCoefficient d r t*((1+‖z‖)^3*Real.exp (-(1/8 : ℝ)*‖z‖^2)) := by
  have hK := heat_kernel_iteratedFDeriv_le d n hn t t t ht le_rfl le_rfl z
  have hD : 1+2*(1/(4*t))≤2*(1/t) := by
    apply (mul_le_mul_iff_right₀ ht).mp
    field_simp [ht.ne']
    nlinarith
  have hD3 := pow_le_pow_left₀ (by positivity : 0≤1+2*(1/(4*t))) hD 3
  have hsq : r^2≤‖z‖^2 := pow_le_pow_left₀ hr hz 2
  have hExp : Real.exp (-(1/(4*t))*‖z‖^2)≤
      Real.exp (-r^2/(8*t))*Real.exp (-(1/8 : ℝ)*‖z‖^2) := by
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    apply (mul_le_mul_iff_right₀ (by positivity : 0<8*t)).mp
    field_simp [ht.ne']
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sq_nonneg ‖z‖)]
  calc
    ‖iteratedFDeriv ℝ n (Heat.kernel d t) z‖≤
        ((4*Real.pi*t)^(-(d : ℝ)/2)*(6*(1+2*(1/(4*t)))^3))*
          (1+‖z‖)^3*Real.exp (-(1/(4*t))*‖z‖^2) := hK
    _≤(((4*Real.pi)^(-(d : ℝ)/2)*(1/t)^d)*(6*(2*(1/t))^3))*(1+‖z‖)^3*
        (Real.exp (-r^2/(8*t))*Real.exp (-(1/8 : ℝ)*‖z‖^2)) := by
      gcongr
      exact heat_prefactor_small_time_le d t ht ht1
    _=smallTimeTailCoefficient d r t*((1+‖z‖)^3*Real.exp (-(1/8 : ℝ)*‖z‖^2)) := by
      dsimp only [smallTimeTailCoefficient]
      rw [pow_add,mul_pow]
      ring

end HarmonicMeasure.Annular
