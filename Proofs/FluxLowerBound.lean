module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic

@[expose] public section


/-! A true unit source flux and a uniform Harnack comparison yield a uniform
strict floor. All product integrability is explicit and used before integration. -/
noncomputable section
open Filter Set MeasureTheory
namespace HarmonicMeasure.Annular
set_option maxHeartbeats 600000

theorem uniform_positive_floor_of_flux {E J : Type*} [MeasurableSpace E]
    (μ : Measure E) (A : Set E) (f : J → E → ℝ) (q : E → ℝ)
    (hq : Integrable q μ) (hqSupp : ∀ x,q x≠0 → x∈A)
    (hNonneg : ∀ j,∀ x∈A,0≤f j x)
    (D : ℝ) (hD : 1≤D) (hComp : ∀ j,∀ x∈A,∀ y∈A,f j x≤D*f j y)
    (hFlux : ∀ j,Integrable (fun x => f j x*q x) μ ∧ (∫ x,f j x*q x ∂μ)=1) :
    ∃ a : ℝ,0<a ∧ ∀ j,∀ x∈A,a≤f j x := by
  let M : ℝ := ∫ x,|q x| ∂μ
  have hM : 0≤M := integral_nonneg (fun _ => abs_nonneg _)
  have hiQ : Integrable (fun x => |q x|) μ := by simpa only [Real.norm_eq_abs] using hq.norm
  have hDen : 0<D*(M+1) := mul_pos (by linarith) (by linarith)
  refine ⟨1/(D*(M+1)),div_pos zero_lt_one hDen,?_⟩
  intro j z hz
  have hFz : 0≤f j z := hNonneg j z hz
  have hPoint (x : E) : f j x*q x≤(D*f j z)*|q x| := by
    by_cases hqx : q x=0
    · simp [hqx]
    · have hx : x∈A := hqSupp x hqx
      exact (mul_le_mul_of_nonneg_left (le_abs_self (q x)) (hNonneg j x hx)).trans
        (mul_le_mul_of_nonneg_right (hComp j x hx z hz) (abs_nonneg _))
  have hBound : 1≤(D*f j z)*M := by
    calc
      1=(∫ x,f j x*q x ∂μ) := (hFlux j).2.symm
      _≤∫ x,(D*f j z)*|q x| ∂μ :=
        integral_mono_ae (hFlux j).1 (hiQ.const_mul _) (ae_of_all _ hPoint)
      _=(D*f j z)*M := by rw [integral_const_mul]
  apply (div_le_iff₀ hDen).mpr
  have hDf : 0≤D*f j z := mul_nonneg (by linarith) hFz
  nlinarith

end HarmonicMeasure.Annular
