module

public import HarmonicMeasure.Relaxation.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section


noncomputable section
open Set MeasureTheory intervalIntegral
open scoped Topology
set_option autoImplicit false

namespace HarmonicMeasure.Relaxation

theorem comparison_kernel_hasDerivAt {m : ℕ} (hm : 1 ≤ m) (h z : ℝ) :
    HasDerivAt (fun x : ℝ => (1+h*x/(m : ℝ))^m)
      (h*(1+h*z/(m : ℝ))^(m-1)) z := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hb : HasDerivAt (fun x : ℝ => 1+h*x/(m : ℝ)) (h/(m : ℝ)) z := by
    simpa using (((hasDerivAt_id z).const_mul h).div_const (m : ℝ)).const_add 1
  convert hb.pow m using 1
  field_simp
  <;> ring

theorem comparison_kernel_factor {m : ℕ} (hm : 1 ≤ m) (h z : ℝ) :
    (1+h*z/(m : ℝ))^m =
      (1+h*z/(m : ℝ))*(1+h*z/(m : ℝ))^(m-1) := by
  simpa only [Nat.sub_add_cancel hm] using
    (pow_succ' (1+h*z/(m : ℝ)) (m-1))

/-- General integration-by-parts identity. Every integral is an actual interval
integral; the hypotheses are derivatives and continuity of the given weight. -/
theorem smooth_endpoint_identity {m : ℕ} (hm : 1 ≤ m)
    (G D E : ℝ → ℝ) (hG : Continuous G) (hD : Continuous D) (hE : Continuous E)
    (dG : ∀ z, HasDerivAt G (D z) z) (dD : ∀ z, HasDerivAt D (E z) z)
    (h t : ℝ) :
    endpoint m G h t = (h-1)*G 0-D 0 +
      (1+h*t/(m : ℝ))^m*(G t/t+D t) +
      ∫ z in (0 : ℝ)..t,
        h^2/(m : ℝ)*(1+h*z/(m : ℝ))^(m-1)*(G z+z*D z) -
          (1+h*z/(m : ℝ))^m*(D z+E z) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  let C : ℝ → ℝ := fun z => (1+h*z/(m : ℝ))^m
  let K : ℝ → ℝ := fun z => (1+h*z/(m : ℝ))^(m-1)
  let a : ℝ := h*(1-(1-1/(m : ℝ))*h)
  let F : ℝ → ℝ := fun z => C z*((h-1)*G z-D z)
  let F' : ℝ → ℝ := fun z => h*K z*((h-1)*G z-D z) +
    C z*((h-1)*D z-E z)
  let V : ℝ → ℝ := fun z => h^2/(m : ℝ)*K z*(G z+z*D z)-C z*(D z+E z)
  have hC : Continuous C := by dsimp [C]; fun_prop
  have hK : Continuous K := by dsimp [K]; fun_prop
  have hF' : Continuous F' := by dsimp [F']; fun_prop
  have hKG : Continuous (fun z => K z*G z) := hK.mul hG
  have hV : Continuous V := by dsimp [V]; fun_prop
  have dF (z : ℝ) : HasDerivAt F (F' z) z := by
    exact (comparison_kernel_hasDerivAt hm h z).mul (((dG z).const_mul (h-1)).sub (dD z))
  have hFTC : (∫ z in (0 : ℝ)..t, F' z) = F t-F 0 :=
    integral_eq_sub_of_hasDerivAt (fun z _ => dF z) (hF'.intervalIntegrable 0 t)
  have hpoint (z : ℝ) : V z = F' z + a*(K z*G z) := by
    have hfactor : C z = (1+h*z/(m : ℝ))*K z := comparison_kernel_factor hm h z
    dsimp [V, F', a]
    rw [hfactor]
    field_simp
    <;> ring
  have hVI : (∫ z in (0 : ℝ)..t, V z) = F t-F 0+a*(∫ z in (0 : ℝ)..t, K z*G z) := by
    calc
      (∫ z in (0 : ℝ)..t, V z) = ∫ z in (0 : ℝ)..t, F' z+a*(K z*G z) :=
        integral_congr (fun z _ => hpoint z)
      _ = (∫ z in (0 : ℝ)..t, F' z) + a*(∫ z in (0 : ℝ)..t, K z*G z) := by
        rw [intervalIntegral.integral_add (hF'.intervalIntegrable 0 t)
          ((hKG.intervalIntegrable 0 t).const_mul a), intervalIntegral.integral_const_mul]
      _ = F t-F 0+a*(∫ z in (0 : ℝ)..t, K z*G z) := by rw [hFTC]
  change endpoint m G h t = _+C t*(G t/t+D t)+(∫ z in (0 : ℝ)..t, V z)
  rw [hVI]
  simp only [F, C, mul_zero, zero_div, add_zero, one_pow, one_mul]
  dsimp [endpoint, a, K]
  ring

def expConstant : ℝ := Real.exp (-2)
def exponentialWeight (z : ℝ) : ℝ := expConstant+Real.exp (-z)
def exponentialDerivative (z : ℝ) : ℝ := -Real.exp (-z)
def exponentialSecond (z : ℝ) : ℝ := Real.exp (-z)

theorem exponentialWeight_hasDerivAt (z : ℝ) :
    HasDerivAt exponentialWeight (exponentialDerivative z) z := by
  unfold exponentialWeight exponentialDerivative
  convert! (((hasDerivAt_id z).neg.exp).const_add expConstant) using 1 <;>
    simp [mul_neg_one]

theorem exponentialDerivative_hasDerivAt (z : ℝ) :
    HasDerivAt exponentialDerivative (exponentialSecond z) z := by
  unfold exponentialDerivative exponentialSecond
  convert! ((hasDerivAt_id z).neg.exp).neg using 1 <;> simp [mul_neg_one]

/-- The monotonicity quantity is nonnegative, by 1+x <= exp x. -/
theorem exponential_gamma_nonnegative (z : ℝ) :
    0 ≤ exponentialWeight z+z*exponentialDerivative z := by
  have hle := Real.add_one_le_exp (z-2)
  have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-z)).le
  have heq : Real.exp (z-2)*Real.exp (-z) = expConstant := by
    rw [← Real.exp_add]
    unfold expConstant
    congr 1
    ring
  rw [heq] at hmul
  unfold exponentialWeight exponentialDerivative
  nlinarith

theorem exponentialWeight_positive (z : ℝ) : 0 < exponentialWeight z := by
  unfold exponentialWeight expConstant
  positivity

theorem exponential_gamma_hasDerivAt (z : ℝ) :
    HasDerivAt (fun x => x*exponentialWeight x)
      (exponentialWeight z+z*exponentialDerivative z) z := by
  convert! (hasDerivAt_id z).mul (exponentialWeight_hasDerivAt z) using 1 <;> simp

theorem exponential_gamma_monotone : Monotone (fun z => z*exponentialWeight z) := by
  apply monotone_of_deriv_nonneg
  · intro z
    exact (exponential_gamma_hasDerivAt z).differentiableAt
  · intro z
    rw [(exponential_gamma_hasDerivAt z).deriv]
    exact exponential_gamma_nonnegative z

theorem exponentialWeight_isWeight : IsWeight exponentialWeight := by
  refine ⟨fun z _ => (exponentialWeight_positive z).le, ⟨1, ?_⟩, ?_,
    exponential_gamma_monotone.monotoneOn (Icc (0 : ℝ) 2)⟩
  · apply (convex_Icc (0 : ℝ) 2).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun z _ => (exponentialWeight_hasDerivAt z).hasDerivWithinAt)
    intro z hz
    have hexp : Real.exp (-z) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hz.1])
    have hnorm : ‖exponentialDerivative z‖ ≤ (1 : ℝ) := by
      simpa only [exponentialDerivative, norm_neg, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos (-z))] using hexp
    exact_mod_cast hnorm
  · have hcd : ContDiff ℝ 1 exponentialWeight := by
      unfold exponentialWeight
      fun_prop
    refine ⟨{(0, 2)}, ?_, ?_, ?_⟩
    · intro I hI
      have hI' : I = ((0 : ℝ), 2) := Finset.mem_singleton.mp hI
      subst I
      exact Subset.rfl
    · intro z hz
      exact ⟨(0, 2), Finset.mem_singleton_self _, hz⟩
    · intro I _
      exact hcd.contDiffOn


end HarmonicMeasure.Relaxation
