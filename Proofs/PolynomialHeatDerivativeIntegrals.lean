module

public import HeatKernelDerivativeEnvelope
public import GaussianHeatReflection

@[expose] public section


/-! Actual derivative integrals for arbitrary measurable polynomial data.
The envelope is chosen before the function, heat time and spatial center;
it is integrable, and its integral bounds every derivative integral. -/
noncomputable section
open Filter MeasureTheory Metric
open HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology ContDiff
namespace HarmonicMeasure.Annular
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10

def heatDerivativeEnvelopeConstant (d : ℕ) (δ T R : ℝ) : ℝ :=
  ((4*Real.pi*δ)^(-(d : ℝ)/2)*(6*(1+2*(1/(4*δ)))^3))*
    ((1+R)^3*Real.exp ((1/(4*T))*R^2))

def polynomialHeatEnvelope (d P : ℕ) (C δ T R : ℝ) (y : Ambient d) : ℝ :=
  (C*heatDerivativeEnvelopeConstant d δ T R+1)*
    ((1+‖y‖)^(P+3)*Real.exp (-(1/(8*T))*‖y‖^2))

theorem polynomial_heat_derivative_domination (d : ℕ) [NeZero d]
    (P : ℕ) (C δ T R : ℝ) (hC : 0≤C) (hδ : 0<δ) (hR : 0≤R)
    (f : Ambient d → ℝ) (hbound : ∀ y,‖f y‖≤C*(1+‖y‖)^P)
    (n : ℕ) (hn : n≤3) (t : ℝ) (hδt : δ≤t) (htT : t≤T)
    (x : Ambient d) (hx : ‖x‖≤R) (y : Ambient d) :
    ‖f y • iteratedFDeriv ℝ n (Heat.kernel d t) (x-y)‖≤polynomialHeatEnvelope d P C δ T R y := by
  have hK := heat_kernel_shifted_iteratedFDeriv_le d n hn δ T t R hδ hδt htT hR x y hx
  change ‖iteratedFDeriv ℝ n (Heat.kernel d t) (x-y)‖≤
    heatDerivativeEnvelopeConstant d δ T R*((1+‖y‖)^3*Real.exp (-(1/(8*T))*‖y‖^2)) at hK
  rw [norm_smul]
  calc
    ‖f y‖*‖iteratedFDeriv ℝ n (Heat.kernel d t) (x-y)‖≤
        (C*(1+‖y‖)^P)*(heatDerivativeEnvelopeConstant d δ T R*
          ((1+‖y‖)^3*Real.exp (-(1/(8*T))*‖y‖^2))) :=
      mul_le_mul (hbound y) hK (norm_nonneg _) (by positivity)
    _=(C*heatDerivativeEnvelopeConstant d δ T R)*
        ((1+‖y‖)^(P+3)*Real.exp (-(1/(8*T))*‖y‖^2)) := by rw [pow_add];ring
    _≤polynomialHeatEnvelope d P C δ T R y :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem polynomial_heat_derivative_integrals_bounded (d : ℕ) [NeZero d]
    (P : ℕ) (C δ T R : ℝ) (hC : 0≤C) (hδ : 0<δ) (hδT : δ≤T) (hR : 0≤R) :
    ∃ B : ℝ,0<B ∧ ∀ (f : Ambient d → ℝ),Measurable f →
      (∀ y,‖f y‖≤C*(1+‖y‖)^P) → ∀ n : ℕ,n≤3 → ∀ t : ℝ,δ≤t → t≤T →
        ∀ x : Ambient d,‖x‖≤R →
          Integrable (fun y => f y • iteratedFDeriv ℝ n (Heat.kernel d t) (x-y)) ∧
          ‖∫ y,f y • iteratedFDeriv ℝ n (Heat.kernel d t) (x-y)‖≤B := by
  have hT : 0<T := hδ.trans_le hδT
  have hint : Integrable (polynomialHeatEnvelope d P C δ T R) :=
    (integrable_polynomial_mul_gaussian (E := Ambient d) (P+3) (1/(8*T)) (by positivity)).const_mul _
  let B : ℝ := ∫ y,polynomialHeatEnvelope d P C δ T R y
  refine ⟨|B|+1,by positivity,?_⟩
  intro f hf hbound n hn t hδt htT x hx
  have hDn : Continuous (iteratedFDeriv ℝ n (Heat.kernel d t)) :=
    ((Heat.kernel_contDiff d t).iteratedFDeriv_right (m := ∞) (by simp)).continuous
  have hm : AEStronglyMeasurable
      (fun y => f y • iteratedFDeriv ℝ n (Heat.kernel d t) (x-y)) volume :=
    hf.aestronglyMeasurable.smul
      ((hDn.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
  have hb : ∀ y,‖f y • iteratedFDeriv ℝ n (Heat.kernel d t) (x-y)‖≤
      polynomialHeatEnvelope d P C δ T R y :=
    polynomial_heat_derivative_domination d P C δ T R hC hδ hR f hbound n hn t hδt htT x hx
  have hi := hint.mono' hm (ae_of_all _ hb)
  refine ⟨hi,?_⟩
  calc
    ‖∫ y,f y • iteratedFDeriv ℝ n (Heat.kernel d t) (x-y)‖≤
        ∫ y,‖f y • iteratedFDeriv ℝ n (Heat.kernel d t) (x-y)‖ := norm_integral_le_integral_norm _
    _≤B := integral_mono_ae hi.norm hint (ae_of_all _ hb)
    _≤|B|+1 := by linarith [le_abs_self B]

end HarmonicMeasure.Annular
