module

public import ParaboloidOpeningBound
public import ParaboloidOpeningFubini

@[expose] public section


/-! Spatially integrated finite-opening lower bound for the actual Hessian.
The opening cutoff T is required only on the actual test support; all
weighted opening integrability and Fubini are proved beforehand. -/
noncomputable section
open Filter MeasureTheory Set InnerProductSpace
open HarmonicMeasure.Reduction
open scoped Topology ContDiff InnerProductSpace
namespace HarmonicMeasure.Contact

theorem paraboloid_opening_lower_integral (d : ℕ) (hd : 0<d)
    (v ψ : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) (hpos : ∀ x,0<v x)
    (hf : ∀ x,0≤hessianTrace v x) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hψn : ∀ x,0≤ψ x) {T : ℝ} (hT : 1≤T)
    (hTbound : ∀ x∈tsupport ψ,paraboloidOpening d v x≤T) :
    (∫ x,ψ x*paraboloidOpening d v x)≤(∫ x,ψ x)+
      (∫ x,ψ x*hessianTrace v x*Real.log (paraboloidOpening d v x))+
      ((d : ℝ)/2)*(∫ x,ψ x*hessianTrace v x)+
      (∫ α in Icc (1 : ℝ) T,∫ x,ψ x*paraboloidDefect d v α x)-
      Real.log T*(∫ x,ψ x*hessianTrace v x) := by
  have hψi : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hcψ
  have hψfi : Integrable (fun x => ψ x*hessianTrace v x) :=
    (hψ.continuous.mul (smooth_hessianTrace_continuous d v hv)).integrable_of_hasCompactSupport hcψ.mul_right
  obtain ⟨hψL,hψfL⟩ := compact_paraboloid_opening_integrabilities d hd v ψ hv hpos hψ hcψ
  have hProd := paraboloid_opening_prod_integrable d hd v hv hpos hf ψ hψ hcψ zero_lt_one T
  have hψI : Integrable (fun x => ψ x*(∫ α in Icc (1 : ℝ) T,paraboloidDefect d v α x)) :=
    hProd.integral_prod_right.congr (ae_of_all _ (fun x => integral_const_mul (ψ x) _))
  have hPoint (x : Ambient d) : ψ x*paraboloidOpening d v x≤ψ x+
      ψ x*hessianTrace v x*Real.log (paraboloidOpening d v x)+
      ((d : ℝ)/2)*(ψ x*hessianTrace v x)+
      ψ x*(∫ α in Icc (1 : ℝ) T,paraboloidDefect d v α x)-Real.log T*(ψ x*hessianTrace v x) := by
    by_cases hx : x∈tsupport ψ
    · have h := mul_le_mul_of_nonneg_left (paraboloid_opening_pointwise_bound d hd v hv hpos hf x (hTbound x hx)) (hψn x)
      convert! h using 1 <;> ring
    · rw [image_eq_zero_of_notMem_tsupport hx]
      simp
  have hRight := (((hψi.add hψfL).add (hψfi.const_mul ((d : ℝ)/2))).add hψI).sub (hψfi.const_mul (Real.log T))
  have hLower := integral_mono hψL hRight hPoint
  have hs := integral_sub (((hψi.add hψfL).add (hψfi.const_mul ((d : ℝ)/2))).add hψI)
    (hψfi.const_mul (Real.log T))
  have ha3 := integral_add ((hψi.add hψfL).add (hψfi.const_mul ((d : ℝ)/2))) hψI
  have ha2 := integral_add (hψi.add hψfL) (hψfi.const_mul ((d : ℝ)/2))
  have ha1 := integral_add hψi hψfL
  simp only [Pi.add_apply,Pi.sub_apply] at hLower hs ha3 ha2 ha1
  rw [hs,ha3,ha2,ha1,integral_const_mul,integral_const_mul] at hLower
  rw [←paraboloid_opening_fubini d hd v hv hpos hf ψ hψ hcψ zero_lt_one T] at hLower
  exact hLower

end HarmonicMeasure.Contact
