module

public import HarmonicMeasure.Relaxation.Smooth
public import HarmonicMeasure.Relaxation.Cutoff

@[expose] public section


noncomputable section
open Set MeasureTheory intervalIntegral Filter
open scoped Topology
set_option autoImplicit false

namespace HarmonicMeasure.Relaxation

theorem IsWeight.continuousOn {G : ℝ → ℝ} (hG : IsWeight G) :
    ContinuousOn G (Icc (0 : ℝ) 2) := by
  obtain ⟨K, hK⟩ := hG.lipschitz
  exact hK.continuousOn

/-- Produce all genuine minorant hypotheses, including the uniform cutoff
estimate, from a bounded admissible weight and an actual endpoint inequality. -/
theorem minorant_of_lower {m : ℕ} (hm : 2 ≤ m) {G B : ℝ → ℝ}
    (hG : IsWeight G) (hBcont : Continuous B)
    (hgrowth : ∃ C : ℝ, 0 ≤ C ∧ ∀ h, |B h| ≤ C*(1+|h|))
    (M : ℝ) (hM : 0 ≤ M) (hGM : ∀ z ∈ Icc (0 : ℝ) 2, G z ≤ M)
    (hlower : ∀ h t, EndpointAdmissible m h t → B h ≤ endpoint m G h t) :
    IsMinorant m G B := by
  refine ⟨hG, hBcont, hlower, ?_⟩
  obtain ⟨C, hC, hbound⟩ := hgrowth
  refine ⟨C+M*3^m, by positivity, ?_, 1, by norm_num, ?_⟩
  · intro h
    have hnon : 0 ≤ M*3^m*(1+|h|) := by positivity
    nlinarith [hbound h]
  · intro ε hε _ h t ht
    exact uniform_cutoff_lower hm hG.continuousOn hG.nonnegative
      C M hC hM hGM hbound hlower hε ht

theorem affine_growth (c d : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h, |c*h+d| ≤ C*(1+|h|) := by
  refine ⟨|c|+|d|, by positivity, ?_⟩
  intro h
  calc
    |c*h+d| ≤ |c*h|+|d| := abs_add_le _ _
    _ = |c| * |h|+|d| := by rw [abs_mul]
    _ ≤ (|c|+|d|)*(1+|h|) := by
      nlinarith [mul_nonneg (abs_nonneg d) (abs_nonneg h), abs_nonneg c]

theorem exponentialWeight_upper {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 2) :
    exponentialWeight z ≤ 1+expConstant := by
  have h := Real.exp_le_one_iff.mpr (by linarith [hz.1] : -z ≤ 0)
  unfold exponentialWeight
  linarith

/-- The exponential affine minorant is proved from the original endpoint
functional and integration by parts; it is not installed as a law constraint. -/
theorem exponential_affine_lower {m : ℕ} (hm : 2 ≤ m)
    {h t : ℝ} (ht : EndpointAdmissible m h t) :
    (1+expConstant)*h-expConstant ≤ endpoint m exponentialWeight h t := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by linarith
  have hG : Continuous exponentialWeight := by unfold exponentialWeight; fun_prop
  have hD : Continuous exponentialDerivative := by unfold exponentialDerivative; fun_prop
  have hE : Continuous exponentialSecond := by unfold exponentialSecond; fun_prop
  rw [smooth_endpoint_identity (by omega : 1 ≤ m) exponentialWeight exponentialDerivative
    exponentialSecond hG hD hE exponentialWeight_hasDerivAt
    exponentialDerivative_hasDerivAt h t]
  have hconstant : (h-1)*exponentialWeight 0-exponentialDerivative 0 =
      (1+expConstant)*h-expConstant := by
    simp only [exponentialWeight, exponentialDerivative, neg_zero, Real.exp_zero]
    ring
  rw [hconstant]
  have hA : 0 ≤ exponentialWeight t/t+exponentialDerivative t := by
    have heq : exponentialWeight t/t+exponentialDerivative t =
        (exponentialWeight t+t*exponentialDerivative t)/t := by
      field_simp [ne_of_gt ht.1]
      <;> ring
    rw [heq]
    exact div_nonneg (exponential_gamma_nonnegative t) ht.1.le
  have hend : 0 ≤ (1+h*t/(m : ℝ))^m*
      (exponentialWeight t/t+exponentialDerivative t) :=
    mul_nonneg (pow_nonneg (admissible_base_nonnegative hm ht ⟨ht.1.le, le_rfl⟩) m) hA
  have hint : 0 ≤ ∫ z in (0 : ℝ)..t,
      h^2/(m : ℝ)*(1+h*z/(m : ℝ))^(m-1)*
        (exponentialWeight z+z*exponentialDerivative z) -
      (1+h*z/(m : ℝ))^m*(exponentialDerivative z+exponentialSecond z) := by
    apply integral_nonneg ht.1.le
    intro z hz
    have hnon := mul_nonneg
      (mul_nonneg (div_nonneg (sq_nonneg h) hm0.le)
        (pow_nonneg (admissible_base_nonnegative hm ht hz) (m-1)))
      (exponential_gamma_nonnegative z)
    simpa only [exponentialDerivative, exponentialSecond, neg_add_cancel, mul_zero, sub_zero] using hnon
  linarith

theorem exponential_affine_isMinorant {m : ℕ} (hm : 2 ≤ m) :
    IsMinorant m exponentialWeight (fun h => (1+expConstant)*h+(-expConstant)) := by
  apply minorant_of_lower hm exponentialWeight_isWeight (by fun_prop)
    (affine_growth (1+expConstant) (-expConstant)) (1+expConstant) (by unfold expConstant; positivity)
    (fun z hz => exponentialWeight_upper hz)
  intro h t ht
  simpa only [sub_eq_add_neg] using exponential_affine_lower hm ht

theorem integral_affine {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hfirst : Integrable (fun h : ℝ => h) ν) (c d : ℝ) :
    (∫ h, c*h+d ∂ν) = c*(∫ h : ℝ, h ∂ν)+d := by
  rw [MeasureTheory.integral_add (hfirst.const_mul c) (integrable_const d),
    MeasureTheory.integral_const_mul]
  simp

/-- Every genuinely feasible law gives a uniform finite upper bound for u. -/
theorem feasible_le_exp {m : ℕ} (hm : 2 ≤ m) {u : ℝ}
    (hu : u ∈ feasibleParameters m) : u ≤ expConstant := by
  obtain ⟨hu0, ν, hν, hfirst, hmean, hconstraints⟩ := hu
  letI : IsProbabilityMeasure ν := hν
  have ha : 0 < expConstant := Real.exp_pos _
  have hc : 0 < 1+expConstant := by positivity
  have hB := hconstraints exponentialWeight _ (exponential_affine_isMinorant hm)
  rw [integral_affine hfirst] at hB
  have hratio : (1+expConstant)*(u/(1+u)) ≤ expConstant := by
    nlinarith [mul_le_mul_of_nonneg_left hmean hc.le]
  have hratio' : (1+expConstant)*u/(1+u) ≤ expConstant := by
    simpa only [mul_div_assoc] using hratio
  have hmul := (div_le_iff₀ (by positivity : 0 < 1+u)).mp hratio'
  nlinarith

theorem feasible_bddAbove {m : ℕ} (hm : 2 ≤ m) : BddAbove (feasibleParameters m) :=
  ⟨expConstant, fun _ hu => feasible_le_exp hm hu⟩

/-- The lower bound now applies to the actual supremum over all admissible laws. -/
theorem lowerBound_le_value {m : ℕ} (hm : 2 ≤ m) : Obstruction.lowerBound m ≤ value m := by
  exact le_csSup (feasible_bddAbove hm) (obstruction_parameter_feasible hm)

theorem value_le_exp {m : ℕ} (hm : 2 ≤ m) : value m ≤ expConstant := by
  exact csSup_le (feasible_nonempty hm) (fun _ hu => feasible_le_exp hm hu)

/-- Theorem 6.3's limit is a limit of the actual optimized relaxation E_m. -/
theorem value_tendsto : Tendsto value atTop (𝓝 (Real.exp (-2))) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' Obstruction.lowerBound_tendsto
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => expConstant) atTop (𝓝 (Real.exp (-2))))
  · filter_upwards [eventually_ge_atTop 2] with m hm
    exact lowerBound_le_value hm
  · filter_upwards [eventually_ge_atTop 2] with m hm
    exact value_le_exp hm

theorem dimension_three_lower : (1 : ℝ)/13 ≤ value 2 := by
  have h := lowerBound_le_value (by norm_num : 2 ≤ (2 : ℕ))
  norm_num [Obstruction.lowerBound, Obstruction.coefficient] at h
  exact h


end HarmonicMeasure.Relaxation
