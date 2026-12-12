module

public import ParaboloidOpeningMeasurable
public import OpeningIntegralLower
public import Mathlib.Analysis.Normed.Group.Bounded

@[expose] public section


/-! Actual finite-opening lower bound and compact-test opening data. Every
profile inequality is instantiated at the genuine Hessian/defect. -/
noncomputable section
open Filter MeasureTheory Set InnerProductSpace
open HarmonicMeasure.Reduction HarmonicMeasure.Analytic
open scoped Topology ContDiff InnerProductSpace Interval
namespace HarmonicMeasure.Contact

theorem paraboloid_opening_pointwise_bound (d : ℕ) (hd : 0<d)
    (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) (hpos : ∀ x,0<v x)
    (hf : ∀ x,0≤hessianTrace v x) (x : Ambient d) {T : ℝ}
    (hLT : paraboloidOpening d v x≤T) :
    paraboloidOpening d v x≤1+hessianTrace v x*Real.log (paraboloidOpening d v x)+
      ((d : ℝ)/2)*hessianTrace v x+
      (∫ α in Icc (1 : ℝ) T,paraboloidDefect d v α x)-hessianTrace v x*Real.log T := by
  let L := paraboloidOpening d v x
  let f := hessianTrace v x
  have hL1 : 1≤L := (paraboloidOpening_bounds d v x).1
  have hLp : 0<L := lt_of_lt_of_le zero_lt_one hL1
  have hLower := finite_opening_profile_lower (fun α => paraboloidDefect d v α x) f L T hL1 hLT
    (integrableOn_paraboloidDefect_opening d hd v hv hpos hf x zero_lt_one T)
    (fun α hα hL => paraboloidDefect_eq_one_below_opening d hd v x hα hL)
    (fun α hL _ => paraboloidDefect_lower_above_opening d hd v hv hf x hL)
  have hfD : f≤(d : ℝ)*L := (hessianTrace_le_dimension_largest d hd v x).trans
    (mul_le_mul_of_nonneg_left (paraboloidOpening_bounds d v x).2.1 (Nat.cast_nonneg d))
  have hRem := trace_quadratic_remainder_le (hf x) hLp hfD
  have hInt : (∫ α in (1 : ℝ)..T,paraboloidDefect d v α x)=
      ∫ α in Icc (1 : ℝ) T,paraboloidDefect d v α x := by
    rw [intervalIntegral.integral_of_le (hL1.trans hLT),integral_Icc_eq_integral_Ioc]
  rw [hInt] at hLower
  change L≤1+f*Real.log L+((d : ℝ)/2)*f+
    (∫ α in Icc (1 : ℝ) T,paraboloidDefect d v α x)-f*Real.log T
  nlinarith only [hLower,hRem]

theorem compact_paraboloid_opening_integrabilities (d : ℕ) (hd : 0<d)
    (v ψ : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) (hpos : ∀ x,0<v x)
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    Integrable (fun x => ψ x*paraboloidOpening d v x) ∧
      Integrable (fun x => ψ x*hessianTrace v x*Real.log (paraboloidOpening d v x)) := by
  have hL := paraboloidOpening_continuous d hd v hv hpos
  have hLog : Continuous (fun x => Real.log (paraboloidOpening d v x)) :=
    hL.log (fun x => (lt_of_lt_of_le zero_lt_one (paraboloidOpening_bounds d v x).1).ne')
  have hcL : HasCompactSupport (fun x => ψ x*paraboloidOpening d v x) := hcψ.mul_right
  have hcf : HasCompactSupport (fun x => ψ x*hessianTrace v x) := hcψ.mul_right
  have hcfl : HasCompactSupport (fun x => ψ x*hessianTrace v x*Real.log (paraboloidOpening d v x)) := hcf.mul_right
  exact ⟨(hψ.continuous.mul hL).integrable_of_hasCompactSupport hcL,
    ((hψ.continuous.mul (smooth_hessianTrace_continuous d v hv)).mul hLog).integrable_of_hasCompactSupport hcfl⟩

theorem exists_opening_bound_on_test_support (d : ℕ) (hd : 0<d)
    (v ψ : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) (hpos : ∀ x,0<v x)
    (hcψ : HasCompactSupport ψ) :
    ∃ T : ℝ,1≤T ∧ ∀ x∈tsupport ψ,paraboloidOpening d v x≤T := by
  obtain ⟨T0,hT0⟩ := hcψ.exists_bound_of_continuousOn
    (paraboloidOpening_continuous d hd v hv hpos).continuousOn
  refine ⟨max 1 T0,le_max_left _ _,?_⟩
  intro x hx
  exact ((le_abs_self _).trans (hT0 x hx)).trans (le_max_right _ _)

end HarmonicMeasure.Contact
