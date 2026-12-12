module

public import ParaboloidOpening
public import Mathlib.MeasureTheory.Integral.IntegrableOn

@[expose] public section


/-! Joint measurability in the actual opening and spatial point, before
finite-opening integration or Fubini. No parameter measurability is assumed. -/
noncomputable section
open Filter MeasureTheory Set InnerProductSpace
open HarmonicMeasure.Reduction
open scoped Topology ContDiff InnerProductSpace
namespace HarmonicMeasure.Contact

theorem paraboloidDefect_joint_measurable (d : ℕ) (hd : 0<d)
    (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) (hpos : ∀ x,0<v x) :
    Measurable (fun p : ℝ × Ambient d => paraboloidDefect d v p.1 p.2) := by
  let T : Set (ℝ × Ambient d) := {p | largestHessianEigenvalue d v p.2≤p.1 ∧ energyWeight v p.2/2≤p.1}
  let A : ℝ × Ambient d → Ambient d →L[ℝ] Ambient d := fun p => 1-p.1⁻¹ • rawHessian v p.2
  have hT : MeasurableSet T := by
    exact ((isClosed_le ((largestHessianEigenvalue_continuous d hd v hv).comp continuous_snd) continuous_fst).inter
      (isClosed_le (((smooth_energyWeight_continuous d v hv hpos).div_const 2).comp continuous_snd) continuous_fst)).measurableSet
  have hA : Measurable A := measurable_const.sub
    (measurable_fst.inv.smul ((smooth_rawHessian_continuous d v hv).measurable.comp measurable_snd))
  have hD : Measurable (fun p => (A p).det) := ContinuousLinearMap.continuous_det.measurable.comp hA
  have heq : (fun p : ℝ × Ambient d => paraboloidDefect d v p.1 p.2)=
      (fun p => 1-T.indicator (fun q => (A q).det) p) := by
    funext p
    by_cases hp : p∈T
    · have hS : p.2∈paraboloidAdmissible d v p.1 :=
        (paraboloidAdmissible_eigenvalue_iff d hd v p.1 p.2).mpr hp
      simp only [paraboloidDefect,paraboloidJacobian,indicator_of_mem hS,indicator_of_mem hp,A]
    · have hS : p.2∉paraboloidAdmissible d v p.1 := fun h => hp
        ((paraboloidAdmissible_eigenvalue_iff d hd v p.1 p.2).mp h)
      simp only [paraboloidDefect,paraboloidJacobian,indicator_of_notMem hS,indicator_of_notMem hp,sub_zero]
  rw [heq]
  exact measurable_const.sub (hD.indicator hT)

theorem paraboloidDefect_opening_measurable (d : ℕ) (hd : 0<d)
    (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) (hpos : ∀ x,0<v x) (x : Ambient d) :
    Measurable (fun α : ℝ => paraboloidDefect d v α x) := by
  have hp : Measurable (fun α : ℝ => (α,x)) := measurable_id.prodMk measurable_const
  have hc := (paraboloidDefect_joint_measurable d hd v hv hpos).comp hp
  simpa only [Function.comp_def] using hc

theorem integrableOn_paraboloidDefect_opening (d : ℕ) (hd : 0<d)
    (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) (hpos : ∀ x,0<v x)
    (hf : ∀ x,0≤hessianTrace v x) (x : Ambient d) {a : ℝ} (ha : 0<a) (T : ℝ) :
    IntegrableOn (fun α : ℝ => paraboloidDefect d v α x) (Icc a T) := by
  have hOne : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc a T) := continuous_const.integrableOn_Icc
  apply hOne.mono' (paraboloidDefect_opening_measurable d hd v hv hpos x).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with α hα
  obtain ⟨hl,hu⟩ := paraboloidDefect_bounds d hd v hv hf (ha.trans_le hα.1) x
  rw [Real.norm_eq_abs,abs_of_nonneg hl]
  exact hu

end HarmonicMeasure.Contact
