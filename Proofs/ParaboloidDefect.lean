module

public import ParaboloidArea
public import ParaboloidDeterminant

@[expose] public section


/-! The literal Section3 Jacobian defect, including all measurability and
pointwise positivity facts needed before any global integral is taken. -/
noncomputable section
open Filter MeasureTheory Set InnerProductSpace
open HarmonicMeasure.Reduction
open scoped Topology ENNReal ContDiff InnerProductSpace
namespace HarmonicMeasure.Contact

def paraboloidJacobian (d : ℕ) (v : Ambient d → ℝ) (α : ℝ) : Ambient d → ℝ :=
  (paraboloidAdmissible d v α).indicator (fun x => (1-α⁻¹ • rawHessian v x).det)

def paraboloidDefect (d : ℕ) (v : Ambient d → ℝ) (α : ℝ) (x : Ambient d) : ℝ :=
  1-paraboloidJacobian d v α x

theorem paraboloidJacobian_measurable (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x,0<v x) (α : ℝ) :
    Measurable (paraboloidJacobian d v α) :=
  (ContinuousLinearMap.continuous_det.comp (continuous_const.sub
    ((smooth_rawHessian_continuous d v hv).const_smul α⁻¹))).measurable.indicator
      (isClosed_paraboloidAdmissible d v hv hpos α).measurableSet

theorem paraboloidDefect_measurable (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x,0<v x) (α : ℝ) :
    Measurable (paraboloidDefect d v α) :=
  measurable_const.sub (paraboloidJacobian_measurable d v hv hpos α)

theorem paraboloidJacobian_bounds (d : ℕ) (hd : 0<d) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (hf : ∀ x,0≤hessianTrace v x) {α : ℝ} (hα : 0<α)
    (x : Ambient d) : 0≤paraboloidJacobian d v α x ∧ paraboloidJacobian d v α x≤1 := by
  by_cases hx : x∈paraboloidAdmissible d v α
  · simpa only [paraboloidJacobian,indicator_of_mem hx] using
      paraboloid_derivative_det_bounds d hd v hv hf hα x hx
  · simp only [paraboloidJacobian,indicator_of_notMem hx,zero_le_one,le_refl,and_self]

theorem paraboloidDefect_bounds (d : ℕ) (hd : 0<d) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (hf : ∀ x,0≤hessianTrace v x) {α : ℝ} (hα : 0<α)
    (x : Ambient d) : 0≤paraboloidDefect d v α x ∧ paraboloidDefect d v α x≤1 := by
  obtain ⟨hl,hu⟩ := paraboloidJacobian_bounds d hd v hv hf hα x
  dsimp [paraboloidDefect]
  constructor <;> linarith

theorem paraboloidDefect_weighted_area (d : ℕ) (hd : 0<d)
    (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) (hpos : ∀ x,0<v x)
    (hf : ∀ x,0≤hessianTrace v x) (P : ℝ) (hP : 0≤P) (hbound : ∀ x,v x≤P)
    {α : ℝ} (hα : 0<α) (ψ : Ambient d → ℝ≥0∞) (hψ : Measurable ψ) :
    (∫⁻ y,ψ y)≤∫⁻ x,ENNReal.ofReal (paraboloidJacobian d v α x)*ψ (paraboloidMap d v α x) := by
  have ha := paraboloid_weighted_area d v hv hpos P hP hbound hα ψ hψ
  have hS := (isClosed_paraboloidAdmissible d v hv hpos α).measurableSet
  rw [← lintegral_indicator hS] at ha
  convert! ha using 1
  apply lintegral_congr
  intro x
  by_cases hx : x∈paraboloidAdmissible d v α
  · simp only [paraboloidJacobian,indicator_of_mem hx]
    rw [abs_of_nonneg (paraboloid_derivative_det_bounds d hd v hv hf hα x hx).1]
  · simp only [paraboloidJacobian,indicator_of_notMem hx,ENNReal.ofReal_zero,zero_mul]

end HarmonicMeasure.Contact
