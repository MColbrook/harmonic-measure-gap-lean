module

public import GaussianPolynomialDomination
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section


/-! Explicit bounds on the genuine first three Frechet derivatives of a
Gaussian. These bounds will dominate the derivative integrals uniformly. -/
noncomputable section
open Filter MeasureTheory InnerProductSpace
open scoped ENNReal NNReal Topology ContDiff
namespace HarmonicMeasure.Annular
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]

def negativeQuadratic (b : ℝ) (x : E) : ℝ := -b*‖x‖^2

theorem negativeQuadratic_contDiff (b : ℝ) : ContDiff ℝ ∞ (negativeQuadratic (E := E) b) :=
  contDiff_const.mul (contDiff_id.norm_sq (𝕜 := ℝ))

theorem negativeQuadratic_hasFDerivAt (b : ℝ) (x : E) :
    HasFDerivAt (negativeQuadratic b) ((-2*b) • innerSL ℝ x) x := by
  have h : HasFDerivAt (fun y : E => ‖y‖^2) (2 • innerSL ℝ x) x := by
    simpa using (hasFDerivAt_id x).norm_sq
  convert h.const_mul (-b) using 1 <;> ext z <;> simp [negativeQuadratic,smul_smul] <;> ring

theorem negativeQuadratic_derivative_norms (b : ℝ) (hb : 0≤b) (x : E) :
    ‖iteratedFDeriv ℝ 1 (negativeQuadratic b) x‖=2*b*‖x‖ ∧
    ‖iteratedFDeriv ℝ 2 (negativeQuadratic b) x‖=2*b ∧
    ‖iteratedFDeriv ℝ 3 (negativeQuadratic b) x‖=0 := by
  let Q : E →L[ℝ] E →L[ℝ] ℝ := (-2*b) • innerSL ℝ
  have h₁ : fderiv ℝ (negativeQuadratic (E := E) b)=fun x => Q x :=
    funext fun x => (negativeQuadratic_hasFDerivAt b x).fderiv
  have h₂ : fderiv ℝ (fderiv ℝ (negativeQuadratic (E := E) b))=fun _ => Q := by
    rw [h₁]
    exact funext fun x => (Q.hasFDerivAt (x := x)).fderiv
  have h₃ : fderiv ℝ (fderiv ℝ (fderiv ℝ (negativeQuadratic (E := E) b)))=fun _ => 0 := by
    rw [h₂]
    funext x
    exact fderiv_const_apply _
  have hfirst : ‖fderiv ℝ (negativeQuadratic b) x‖=2*b*‖x‖ := by
    rw [(negativeQuadratic_hasFDerivAt b x).fderiv,norm_smul,Real.norm_eq_abs,
      abs_of_nonpos (by linarith : -2*b≤0),innerSL_apply_norm]
    ring
  have hsecond : ‖fderiv ℝ (fderiv ℝ (negativeQuadratic b)) x‖=2*b := by
    rw [h₂]
    dsimp only [Q]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonpos (by linarith : -2*b≤0),innerSL_norm]
    ring
  refine ⟨?_,?_,?_⟩
  · rwa [norm_iteratedFDeriv_one]
  · rw [show (2 : ℕ)=1+1 by rfl,←norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one]
    exact hsecond
  · rw [show (3 : ℕ)=2+1 by rfl,←norm_iteratedFDeriv_fderiv,
      show (2 : ℕ)=1+1 by rfl,←norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one,h₃]
    simp

theorem gaussian_iteratedFDeriv_le (n : ℕ) (hn : n≤3) (b : ℝ) (hb : 0≤b) (x : E) :
    ‖iteratedFDeriv ℝ n (fun z : E => Real.exp (-b*‖z‖^2)) x‖≤
      (n.factorial : ℝ)*Real.exp (-b*‖x‖^2)*(1+2*b*(1+‖x‖))^n := by
  let D : ℝ := 1+2*b*(1+‖x‖)
  have hD₀ : 0≤D := by dsimp only [D];positivity
  have hD₁ : 1≤D := by dsimp only [D];nlinarith [norm_nonneg x]
  have hD₂ : 2*b≤D := by dsimp only [D];nlinarith [mul_nonneg hb (norm_nonneg x)]
  have hDfirst : 2*b*‖x‖≤D := by dsimp only [D];nlinarith
  obtain ⟨h₁,h₂,h₃⟩ := negativeQuadratic_derivative_norms b hb x
  have hDer : ∀ i : ℕ, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i (negativeQuadratic b) x‖≤D^i := by
    intro i hi hin
    have hi3 : i≤3 := hin.trans hn
    interval_cases i
    · simpa only [pow_one] using h₁.le.trans hDfirst
    · rw [h₂]
      nlinarith [sq_nonneg (D-1)]
    · rw [h₃]
      positivity
  have he (i : ℕ) :
      ‖iteratedFDeriv ℝ i Real.exp (negativeQuadratic b x)‖=Real.exp (negativeQuadratic b x) := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hExp : iteratedDeriv i Real.exp=Real.exp := by
      simpa only [one_mul,one_pow] using iteratedDeriv_exp_const_mul i 1
    rw [hExp,Real.norm_eq_abs,Real.abs_exp]
  have h := norm_iteratedFDeriv_comp_le Real.contDiff_exp (negativeQuadratic_contDiff (E := E) b)
    (by simp : (n : WithTop ℕ∞)≤(∞ : WithTop ℕ∞)) x (C := Real.exp (negativeQuadratic b x)) (D := D)
    (fun i _ => (he i).le) hDer
  simpa only [Function.comp_def,negativeQuadratic,D] using h


end HarmonicMeasure.Annular
