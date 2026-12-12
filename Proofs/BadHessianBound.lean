module

public import BadHessianDomain

@[expose] public section


/-! A crude true bad-set bound requires only an upper Hessian bound and
individual positivity. It is used on terminal stopping balls, whose total
coded mass is one, so no small local loss is needed there. -/
noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace
namespace HarmonicMeasure.Contact

theorem badHessianLoss_le_two_hessian (d : ℕ) (v : Ambient d → ℝ) (C : ℝ)
    (hC : 1≤C) (x : Ambient d) (hv : 0<v x) :
    badHessianLoss d v C x≤2*‖rawHessian v x‖ := by
  by_cases hx : C*energyWeight v x<‖rawHessian v x‖
  · have hW : 0≤energyWeight v x := pointWeight_nonnegative _ _ hv
    have hWH : energyWeight v x≤‖rawHessian v x‖ :=
      (le_mul_of_one_le_left hW hC).trans hx.le
    rw [badHessianLoss,indicator_of_mem (show x∈{y | C*energyWeight v y<‖rawHessian v y‖} from hx)]
    linarith
  · rw [badHessianLoss,indicator_of_notMem (show x∉{y | C*energyWeight v y<‖rawHessian v y‖} from hx)]
    positivity

theorem badHessian_literal_integral_le_uniform (d : ℕ) (v : Ambient d → ℝ)
    (hv : Measurable v) (K : Set (Ambient d)) (hK : IsCompact K)
    (hpos : ∀ x∈K,0<v x) (B : ℝ) (hB : 0≤B)
    (hH : ∀ x∈K,‖rawHessian v x‖≤B) (C : ℝ) (hC : 1≤C) :
    IntegrableOn (fun x => energyWeight v x+‖rawHessian v x‖)
      (K∩{y | C*energyWeight v y<‖rawHessian v y‖}) ∧
      (∫ x in K∩{y | C*energyWeight v y<‖rawHessian v y‖},energyWeight v x+‖rawHessian v x‖)≤
        2*B*volume.real K := by
  let μ : Measure (Ambient d) := volume.restrict K
  have hμ : IsFiniteMeasure μ := ⟨by simpa only [μ,Measure.restrict_apply_univ] using hK.measure_lt_top⟩
  letI := hμ
  have hPoint (x : Ambient d) (hx : x∈K) : badHessianLoss d v C x≤2*B :=
    (badHessianLoss_le_two_hessian d v C hC x (hpos x hx)).trans
      (mul_le_mul_of_nonneg_left (hH x hx) (by norm_num))
  have hi : IntegrableOn (badHessianLoss d v C) K := by
    apply (integrable_const (2*B)).mono' (badHessianLoss_measurable d v hv C).aestronglyMeasurable
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (badHessianLoss_nonnegative d v C x (hpos x hx))]
    exact hPoint x hx
  refine ⟨badHessianLoss_literal_integrableOn d v hv K C hi,?_⟩
  rw [←badHessianLossIntegral_eq_literal_domain d v hv K C]
  calc
    (∫ x in K,badHessianLoss d v C x)≤∫ _x in K,2*B := integral_mono_ae hi (integrable_const _) (by
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      exact hPoint x hx)
    _=2*B*volume.real K := by simp only [integral_const,measureReal_def,Measure.restrict_apply_univ,smul_eq_mul,mul_comm]

end HarmonicMeasure.Contact
