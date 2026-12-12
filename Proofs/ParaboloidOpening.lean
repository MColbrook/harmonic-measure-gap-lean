module

public import ParaboloidDefect

@[expose] public section


/-! Exact opening thresholds, trace/eigenvalue comparisons and finite-opening
lower estimates, for the literal Hessian and defect of Section3. -/
noncomputable section
open Filter MeasureTheory Set InnerProductSpace
open HarmonicMeasure.Reduction
open scoped Topology ContDiff InnerProductSpace BigOperators
namespace HarmonicMeasure.Contact

theorem hessianTrace_le_dimension_largest (d : ℕ) (hd : 0<d)
    (v : Ambient d → ℝ) (x : Ambient d) :
    hessianTrace v x≤(d : ℝ)*largestHessianEigenvalue d v x := by
  have hq := (largestHessianEigenvalue_le_iff d hd v x (largestHessianEigenvalue d v x)).mp le_rfl
  rw [hessianTrace,LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin d) ℝ)]
  calc
    _≤∑ _i : Fin d,largestHessianEigenvalue d v x := by
      apply Finset.sum_le_sum
      intro i _
      simpa [ContinuousLinearMap.coe_coe,(EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one] using
        hq ((EuclideanSpace.basisFun (Fin d) ℝ) i)
    _=_ := by simp

theorem largestHessianEigenvalue_nonneg (d : ℕ) (hd : 0<d)
    (v : Ambient d → ℝ) (x : Ambient d) (hf : 0≤hessianTrace v x) :
    0≤largestHessianEigenvalue d v x := by
  have h := hessianTrace_le_dimension_largest d hd v x
  have hdR : (0 : ℝ)<d := by exact_mod_cast hd
  nlinarith

theorem normalSecond_le_largestHessianEigenvalue (d : ℕ) (hd : 0<d)
    (v : Ambient d → ℝ) (x : Ambient d) (hf : 0≤hessianTrace v x) :
    normalSecond (rawHessian v x) (gradient v x)≤largestHessianEigenvalue d v x := by
  have hq := (largestHessianEigenvalue_le_iff d hd v x (largestHessianEigenvalue d v x)).mp le_rfl
  have h := hq (unitGradient (gradient v x))
  have hn := unitGradient_norm_le_one (gradient v x)
  have hLargest := largestHessianEigenvalue_nonneg d hd v x hf
  have hs : ‖unitGradient (gradient v x)‖^2≤1 := by
    nlinarith [norm_nonneg (unitGradient (gradient v x))]
  exact h.trans ((mul_le_mul_of_nonneg_left hs hLargest).trans_eq (mul_one _))

theorem paraboloidOpening_bounds (d : ℕ) (v : Ambient d → ℝ) (x : Ambient d) :
    1≤paraboloidOpening d v x ∧ largestHessianEigenvalue d v x≤paraboloidOpening d v x ∧
      energyWeight v x/2≤paraboloidOpening d v x := by
  exact ⟨le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

theorem paraboloidDefect_eq_one_below_opening (d : ℕ) (hd : 0<d)
    (v : Ambient d → ℝ) (x : Ambient d) {α : ℝ} (hα : 1≤α)
    (hL : α<paraboloidOpening d v x) : paraboloidDefect d v α x=1 := by
  have hnot : x∉paraboloidAdmissible d v α := by
    intro hx
    have hb := (paraboloidAdmissible_eigenvalue_iff d hd v α x).mp hx
    have he : paraboloidOpening d v x≤α := max_le hα (max_le hb.1 hb.2)
    exact (not_lt_of_ge he) hL
  simp only [paraboloidDefect,paraboloidJacobian,indicator_of_notMem hnot,sub_zero]

theorem mem_paraboloidAdmissible_above_opening (d : ℕ) (hd : 0<d)
    (v : Ambient d → ℝ) (x : Ambient d) {α : ℝ}
    (hL : paraboloidOpening d v x≤α) : x∈paraboloidAdmissible d v α := by
  apply (paraboloidAdmissible_eigenvalue_iff d hd v α x).mpr
  exact ⟨(paraboloidOpening_bounds d v x).2.1.trans hL,
    (paraboloidOpening_bounds d v x).2.2.trans hL⟩

theorem paraboloidDefect_lower_above_opening (d : ℕ) (hd : 0<d)
    (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) (hf : ∀ x,0≤hessianTrace v x)
    (x : Ambient d) {α : ℝ} (hL : paraboloidOpening d v x≤α) :
    hessianTrace v x/α-(hessianTrace v x/α)^2/2≤paraboloidDefect d v α x := by
  have hα : 0<α := lt_of_lt_of_le zero_lt_one ((paraboloidOpening_bounds d v x).1.trans hL)
  have hx := mem_paraboloidAdmissible_above_opening d hd v x hL
  have hdet := paraboloid_derivative_det_quadratic d hd v hv hf hα x hx
  simp only [paraboloidDefect,paraboloidJacobian,indicator_of_mem hx]
  linarith

end HarmonicMeasure.Contact
