module

public import CompactLaplacianTest
public import EntropyPrimitive

@[expose] public section


/-! Exact localized entropy identity and a uniform, explicit cutoff error.
This proves the manuscript's bounded O_psi(1) remainder for every smooth
0<v≤1, without supplying that remainder as a heat-profile assumption. -/
noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.Reduction
open scoped Topology ContDiff InnerProductSpace
namespace HarmonicMeasure.Contact

theorem entropy_energy_integral_identity (d : ℕ) (v ψ : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x,0<v x)
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    Integrable (fun x => ψ x*energyWeight v x) ∧
      Integrable (fun x => ψ x*(hessianTrace v x*Real.log (v x))) ∧
      (∫ x,ψ x*energyWeight v x)=
        -(∫ x,ψ x*(hessianTrace v x*Real.log (v x)))+
          ∫ x,entropyPrimitive (v x)*hessianTrace ψ x := by
  have hP := entropyPrimitive_comp_contDiff d v hv hpos
  have hGreen := compact_hessianTrace_self_adjoint d (fun x => entropyPrimitive (v x)) ψ hP hψ hcψ
  have hW : Integrable (fun x => ψ x*energyWeight v x) :=
    (hψ.continuous.mul (smooth_energyWeight_continuous d v hv hpos)).integrable_of_hasCompactSupport hcψ.mul_right
  have hA : Integrable (fun x => ψ x*(hessianTrace v x*Real.log (v x))) :=
    (hψ.continuous.mul ((smooth_hessianTrace_continuous d v hv).mul
      (hv.log (fun x => (hpos x).ne')).continuous)).integrable_of_hasCompactSupport hcψ.mul_right
  have hsplit : (∫ x,ψ x*hessianTrace (fun y => entropyPrimitive (v y)) x)=
      (∫ x,ψ x*(hessianTrace v x*Real.log (v x)))+(∫ x,ψ x*energyWeight v x) := by
    rw [←integral_add hA hW]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change ψ x*hessianTrace (fun y => entropyPrimitive (v y)) x=
        ψ x*(hessianTrace v x*Real.log (v x))+ψ x*energyWeight v x
      rw [entropyPrimitive_hessianTrace d v hv hpos x]
      ring
  refine ⟨hW,hA,?_⟩
  linarith [hGreen.2.2]

theorem entropy_energy_uniform_remainder (d : ℕ) (v ψ : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x,0<v x) (hbound : ∀ x,v x≤1)
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    |(∫ x,ψ x*energyWeight v x)+(∫ x,ψ x*(hessianTrace v x*Real.log (v x)))|≤
      ∫ x,|hessianTrace ψ x| := by
  have hId := entropy_energy_integral_identity d v ψ hv hpos hψ hcψ
  have hTrace : Integrable (hessianTrace ψ) := by
    have hh := (integral_mul_compact_hessianTrace d (fun _ => (1 : ℝ)) ψ contDiff_const hψ hcψ).1
    simpa only [one_mul] using hh
  have hR : Integrable (fun x => entropyPrimitive (v x)*hessianTrace ψ x) :=
    (compact_hessianTrace_self_adjoint d (fun x => entropyPrimitive (v x)) ψ
      (entropyPrimitive_comp_contDiff d v hv hpos) hψ hcψ).2.1
  have heq : (∫ x,ψ x*energyWeight v x)+(∫ x,ψ x*(hessianTrace v x*Real.log (v x)))=
      ∫ x,entropyPrimitive (v x)*hessianTrace ψ x := by linarith [hId.2.2]
  rw [heq]
  change ‖∫ x,entropyPrimitive (v x)*hessianTrace ψ x‖≤_
  calc
    _≤∫ x,‖entropyPrimitive (v x)*hessianTrace ψ x‖ := norm_integral_le_integral_norm _
    _≤∫ x,|hessianTrace ψ x| := by
      apply integral_mono hR.norm (by simpa only [Real.norm_eq_abs] using hTrace.norm)
      intro x
      change ‖entropyPrimitive (v x)*hessianTrace ψ x‖≤|hessianTrace ψ x|
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (entropyPrimitive_abs_le_one (hpos x) (hbound x))

end HarmonicMeasure.Contact
