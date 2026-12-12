module

public import CriticalHessianConvergence

@[expose] public section


/-! On C W < |H|, the true energy is controlled by |H| and the gradient
is small using only an upper function bound. No lower bound is needed. -/
noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace
namespace HarmonicMeasure.Contact

def badHessianLoss (d : ℕ) (v : Ambient d → ℝ) (C : ℝ) (x : Ambient d) : ℝ :=
  {y : Ambient d | C*energyWeight v y<‖rawHessian v y‖}.indicator
    (fun y => energyWeight v y+‖rawHessian v y‖) x

theorem badHessianLoss_measurable (d : ℕ) (v : Ambient d → ℝ) (hv : Measurable v) (C : ℝ) :
    Measurable (badHessianLoss d v C) := by
  have hW : Measurable (energyWeight v) := by
    change Measurable (fun x => ‖gradient v x‖^2/v x)
    have hg := arbitrary_gradient_measurable d v
    have hN : Measurable (fun x => ‖gradient v x‖^2) := by fun_prop
    exact hN.div hv
  exact (hW.add (arbitrary_rawHessian_norm_measurable d v)).indicator
    (measurableSet_lt (measurable_const.mul hW) (arbitrary_rawHessian_norm_measurable d v))

theorem badHessianLoss_nonnegative (d : ℕ) (v : Ambient d → ℝ) (C : ℝ)
    (x : Ambient d) (hv : 0<v x) : 0≤badHessianLoss d v C x := by
  by_cases hx : C*energyWeight v x<‖rawHessian v x‖
  · rw [badHessianLoss,indicator_of_mem (show x∈{y | C*energyWeight v y<‖rawHessian v y‖} from hx)]
    exact add_nonneg (pointWeight_nonnegative _ _ hv) (norm_nonneg _)
  · simp [badHessianLoss,hx]

theorem badHessianLoss_le_smallGradientHessian (d : ℕ) (v : Ambient d → ℝ)
    (C B β : ℝ) (hC : 1≤C) (hB : 0≤B) (hβ : 0<β) (hCB : B^2<C*β^2)
    (x : Ambient d) (hv : 0<v x) (hvB : v x≤B) (hHB : ‖rawHessian v x‖≤B) :
    badHessianLoss d v C x≤2*smallGradientHessianLoss d v β x := by
  by_cases hx : C*energyWeight v x<‖rawHessian v x‖
  · have hCpos : 0<C := lt_of_lt_of_le zero_lt_one hC
    have hW : 0≤energyWeight v x := pointWeight_nonnegative _ _ hv
    have hMul := (mul_lt_mul_iff_left₀ hv).mpr hx
    have he : (C*energyWeight v x)*v x=C*‖gradient v x‖^2 := by
      change (C*(‖gradient v x‖^2/v x))*v x=C*‖gradient v x‖^2
      field_simp
    rw [he] at hMul
    have hHV : ‖rawHessian v x‖*v x≤B^2 := by
      simpa only [pow_two] using mul_le_mul hHB hvB hv.le hB
    have hScaled : C*‖gradient v x‖^2<C*β^2 := (hMul.trans_le hHV).trans hCB
    have hSq : ‖gradient v x‖^2<β^2 := (mul_lt_mul_iff_right₀ hCpos).mp hScaled
    have hGrad : ‖gradient v x‖<β := (sq_lt_sq₀ (norm_nonneg _) hβ.le).mp hSq
    have hWH : energyWeight v x≤‖rawHessian v x‖ :=
      (le_mul_of_one_le_left hW hC).trans hx.le
    rw [badHessianLoss,indicator_of_mem (show x∈{y | C*energyWeight v y<‖rawHessian v y‖} from hx),
      smallGradientHessianLoss,indicator_of_mem (show x∈{y | ‖gradient v y‖<β} from hGrad)]
    linarith
  · rw [badHessianLoss,indicator_of_notMem (show x∉{y | C*energyWeight v y<‖rawHessian v y‖} from hx)]
    exact mul_nonneg (by norm_num) (smallGradientHessian_nonnegative d v β x)

end HarmonicMeasure.Contact
