module

public import OpeningProductIntegrability
public import OpeningImproperIdentity
public import OpeningErrorIntegrals

@[expose] public section


/-! Passing the finite-opening area budget to the literal absolutely convergent
improper opening expression. The final error is exactly the finite-opening
error; the compact determinant-tail bound is not added to it. -/
noncomputable section
open Filter MeasureTheory Set InnerProductSpace
open HarmonicMeasure.Reduction HarmonicMeasure.Analytic
open scoped Topology ContDiff InnerProductSpace Interval
namespace HarmonicMeasure.Contact
set_option maxHeartbeats 1000000

 theorem paraboloid_improper_opening_budget (d : ℕ) (hd : 0<d)
    (v ψ : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) (hpos : ∀ x,0<v x)
    (hf : ∀ x,0≤hessianTrace v x) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (error : ℝ)
    (hArea : ∀ T : ℝ,1≤T →
      (∫ α in Icc (1 : ℝ) T,∫ x,ψ x*paraboloidDefect d v α x)≤
        Real.log T*(∫ x,ψ x*hessianTrace v x)+error) :
    let L := paraboloidOpening d v
    let R := fun x α => 1-(1-α⁻¹ • rawHessian v x).det-hessianTrace v x/α
    Integrable (fun x => ψ x*(L x-1+∫ α in Ioi (L x),R x α)) ∧
      (∫ x,ψ x*(L x-1+∫ α in Ioi (L x),R x α))≤
        (∫ x,ψ x*hessianTrace v x*Real.log (L x))+error := by
  dsimp only
  let G : ℝ × Ambient d → ℝ := fun p =>
    ψ p.2*(paraboloidDefect d v p.1 p.2-hessianTrace v p.2/p.1)
  let F : ℝ → ℝ := fun α => ∫ x,G (α,x)
  let N := ∫ x,ψ x*hessianTrace v x
  let J : Ambient d → ℝ := fun x => paraboloidOpening d v x-1+
    ∫ α in Ioi (paraboloidOpening d v x),
      1-(1-α⁻¹ • rawHessian v x).det-hessianTrace v x/α
  have hProd := paraboloid_opening_subtracted_prod_integrable d hd v ψ hv hpos hf hψ hcψ
  have hOuter : IntegrableOn F (Ioi 1) := hProd.integral_prod_left
  have hψi : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hcψ
  have hψfi : Integrable (fun x => ψ x*hessianTrace v x) :=
    (hψ.continuous.mul (smooth_hessianTrace_continuous d v hv)).integrable_of_hasCompactSupport hcψ.mul_right
  have hEi (α : ℝ) (hα : 0<α) : Integrable (fun x => ψ x*paraboloidDefect d v α x) := by
    apply hψi.abs.mono' ((hψ.continuous.measurable.mul
      (paraboloidDefect_measurable d v hv hpos α)).aestronglyMeasurable)
    exact ae_of_all _ (fun x => by
      change ‖ψ x*paraboloidDefect d v α x‖≤|ψ x|
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg (paraboloidDefect_bounds d hd v hv hf hα x).1]
      exact (mul_le_mul_of_nonneg_left (paraboloidDefect_bounds d hd v hv hf hα x).2
        (abs_nonneg (ψ x))).trans_eq (mul_one _))
  have hInner (α : ℝ) (hα : 0<α) : F α=(∫ x,ψ x*paraboloidDefect d v α x)-N*α⁻¹ := by
    change (∫ x,ψ x*(paraboloidDefect d v α x-hessianTrace v x/α))=_
    calc
      _ = ∫ x,ψ x*paraboloidDefect d v α x-α⁻¹*(ψ x*hessianTrace v x) := by
        apply integral_congr_ae
        exact ae_of_all _ (fun x => by ring)
      _ = _ := by
        rw [integral_sub (hEi α hα) (hψfi.const_mul α⁻¹),integral_const_mul]
        ring
  have hFinite (T : ℝ) (hT : 1≤T) : (∫ α in (1 : ℝ)..T,F α)≤error := by
    obtain ⟨hiInv,_,_,heInv,_,_⟩ := opening_error_integrability_and_bounds hT
    have hiE := paraboloid_opening_integral_integrable d hd v hv hpos hf ψ hψ hcψ zero_lt_one T
    have hId : (∫ α in (1 : ℝ)..T,F α)=
        (∫ α in Icc (1 : ℝ) T,∫ x,ψ x*paraboloidDefect d v α x)-Real.log T*N := by
      rw [intervalIntegral.integral_of_le hT,← integral_Icc_eq_integral_Ioc]
      calc
        _ = ∫ α in Icc (1 : ℝ) T,(∫ x,ψ x*paraboloidDefect d v α x)-N*α⁻¹ :=
          setIntegral_congr_fun measurableSet_Icc (fun α hα => hInner α (zero_lt_one.trans_le hα.1))
        _ = _ := by
          rw [integral_sub hiE (hiInv.const_mul N),integral_const_mul,heInv]
          ring
    have h := hArea T hT
    rw [hId]
    linarith only [h]
  have hLimit := intervalIntegral_tendsto_integral_Ioi 1 hOuter
    (tendsto_id : Tendsto (fun T : ℝ => T) atTop atTop)
  have hBudget : (∫ α in Ioi (1 : ℝ),F α)≤error :=
    le_of_tendsto hLimit ((eventually_ge_atTop (1 : ℝ)).mono (fun T hT => hFinite T hT))
  have hPoint (x : Ambient d) : ψ x*J x=
      (∫ α in Ioi (1 : ℝ),G (α,x))+ψ x*hessianTrace v x*Real.log (paraboloidOpening d v x) := by
    have hs := (paraboloid_opening_improper_split d hd v hv hpos hf x).2
    change ψ x*J x=(∫ α in Ioi (1 : ℝ),ψ x*(paraboloidDefect d v α x-hessianTrace v x/α))+_
    rw [integral_const_mul,hs]
    dsimp only [J]
    ring
  have hSlice : Integrable (fun x => ∫ α in Ioi (1 : ℝ),G (α,x)) := hProd.integral_prod_right
  have hLog := (compact_paraboloid_opening_integrabilities d hd v ψ hv hpos hψ hcψ).2
  have hJ : Integrable (fun x => ψ x*J x) :=
    (hSlice.add hLog).congr (ae_of_all _ (fun x => (hPoint x).symm))
  refine ⟨hJ,?_⟩
  have hEq : (∫ x,ψ x*J x)=(∫ α in Ioi (1 : ℝ),F α)+
      ∫ x,ψ x*hessianTrace v x*Real.log (paraboloidOpening d v x) := by
    calc
      _ = ∫ x,(∫ α in Ioi (1 : ℝ),G (α,x))+ψ x*hessianTrace v x*Real.log (paraboloidOpening d v x) :=
        integral_congr_ae (ae_of_all _ hPoint)
      _ = _ := by
        rw [integral_add hSlice hLog,← integral_integral_swap hProd]
  rw [hEq]
  linarith only [hBudget]

end HarmonicMeasure.Contact
