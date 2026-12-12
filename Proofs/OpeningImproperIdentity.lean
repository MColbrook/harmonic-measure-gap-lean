module

public import OpeningRemainderBounds
public import ParaboloidOpeningMeasurable

@[expose] public section


/-! Exact splitting of the absolutely convergent opening integral at the
literal max(1,lambda,W/2); no limiting identity is assumed. -/
noncomputable section
open Filter MeasureTheory Set InnerProductSpace Real
open HarmonicMeasure.Reduction
open scoped Topology ContDiff InnerProductSpace Interval
namespace HarmonicMeasure.Contact
set_option maxHeartbeats 1000000

 theorem paraboloid_opening_improper_split (d : ℕ) (hd : 0<d)
    (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) (hpos : ∀ x,0<v x)
    (hf : ∀ x,0≤hessianTrace v x) (x : Ambient d) :
    let L := paraboloidOpening d v x
    let f := hessianTrace v x
    IntegrableOn (fun α : ℝ => paraboloidDefect d v α x-f/α) (Ioi 1) ∧
      (∫ α in Ioi (1 : ℝ),paraboloidDefect d v α x-f/α)=
        L-1-f*Real.log L+
          ∫ α in Ioi L,1-(1-α⁻¹ • rawHessian v x).det-f/α := by
  dsimp only
  let L := paraboloidOpening d v x
  let f := hessianTrace v x
  let g : ℝ → ℝ := fun α => paraboloidDefect d v α x-f/α
  let R : ℝ → ℝ := fun α => 1-(1-α⁻¹ • rawHessian v x).det-f/α
  have hL : 1≤L := (paraboloidOpening_bounds d v x).1
  have hLp : 0<L := zero_lt_one.trans_le hL
  have hE := integrableOn_paraboloidDefect_opening d hd v hv hpos hf x zero_lt_one L
  have hiInv : IntegrableOn (fun α : ℝ => α⁻¹) (Icc 1 L) :=
    (continuousOn_id.inv₀ (fun α hα => (zero_lt_one.trans_le hα.1).ne')).integrableOn_Icc
  have hPrefix : IntegrableOn g (Icc 1 L) := by
    apply (hE.sub (hiInv.const_mul f)).congr_fun _ measurableSet_Icc
    intro α hα
    change paraboloidDefect d v α x-f*α⁻¹=paraboloidDefect d v α x-f/α
    rw [div_eq_mul_inv]
  have hR : IntegrableOn R (Ioi L) := integrableOn_hessian_determinant_remainder d v hv x hL
  have hEq (α : ℝ) (hα : α∈Ioi L) : g α=R α := by
    have hx := mem_paraboloidAdmissible_above_opening d hd v x hα.le
    simp only [g,R,paraboloidDefect,paraboloidJacobian,indicator_of_mem hx]
  have hTail : IntegrableOn g (Ioi L) := hR.congr_fun (fun α hα => (hEq α hα).symm) measurableSet_Ioi
  have hAll : IntegrableOn g (Ioi 1) := by
    rw [← Ioc_union_Ioi_eq_Ioi hL]
    exact (hPrefix.mono_set Ioc_subset_Icc_self).union hTail
  refine ⟨hAll,?_⟩
  have hBelow : (∫ α in (1 : ℝ)..L,g α)=L-1-f*Real.log L := by
    have hi : IntervalIntegrable (fun α : ℝ => α⁻¹) volume 1 L :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hL).mpr hiInv
    calc
      _ = ∫ α in (1 : ℝ)..L,1-f*α⁻¹ := by
        apply intervalIntegral.integral_congr_Ioo_of_le hL
        intro α hα
        rw [show g α=paraboloidDefect d v α x-f/α from rfl,
          paraboloidDefect_eq_one_below_opening d hd v x hα.1.le hα.2]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const (hi.const_mul f),
          intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
          integral_inv_of_pos zero_lt_one hLp,div_one,smul_eq_mul,mul_one]
  have hTailEq : (∫ α in Ioi L,g α)=∫ α in Ioi L,R α :=
    setIntegral_congr_fun measurableSet_Ioi hEq
  have hSplit := intervalIntegral.integral_interval_add_Ioi hAll hTail
  rw [hBelow,hTailEq] at hSplit
  exact hSplit.symm

end HarmonicMeasure.Contact
