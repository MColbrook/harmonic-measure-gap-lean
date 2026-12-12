module

public import HeatKernelIntegration

@[expose] public section


/-! The exact exp(tΔ) semigroup identity for the literal normalized kernels.
The proof completes the Euclidean square and reuses the already checked
translated Gaussian normalization, with all times strictly positive. -/
noncomputable section
open Filter MeasureTheory Set InnerProductSpace
open HarmonicMeasure.Reduction
open scoped Topology InnerProductSpace
namespace HarmonicMeasure.Heat

theorem kernel_product_complete_square (d : ℕ) {t s : ℝ} (ht : 0<t) (hs : 0<s)
    (x z : Ambient d) :
    kernel d t (x-z)*kernel d s z=
      kernel d (t+s) x*kernel d (t*s/(t+s)) (z-(s/(t+s)) • x) := by
  let b : ℝ := t*s/(t+s)
  let c : ℝ := s/(t+s)
  have hsum : 0<t+s := add_pos ht hs
  have hb : 0<b := div_pos (mul_pos ht hs) hsum
  have hN1 : ‖x-z‖^2=‖x‖^2-2*inner ℝ x z+‖z‖^2 := by
    have hh := norm_add_sq_real x (-z)
    simp only [←sub_eq_add_neg,inner_neg_right,norm_neg] at hh
    linarith
  have hN2 : ‖z-c • x‖^2=‖z‖^2-2*c*inner ℝ x z+c^2*‖x‖^2 := by
    have hh := norm_add_sq_real z (-(c • x))
    simp only [←sub_eq_add_neg,inner_neg_right,norm_neg,real_inner_smul_right,
      norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hh
    have hhcomm : inner ℝ z x = inner ℝ x z := real_inner_comm x z
    rw [hhcomm] at hh
    nlinarith only [hh]
  have he : -‖x-z‖^2/(4*t)+(-‖z‖^2/(4*s))=
      -‖x‖^2/(4*(t+s))+(-‖z-c • x‖^2/(4*b)) := by
    rw [hN1,hN2]
    dsimp [b,c]
    field_simp
    <;> ring
  have hpre : (4*Real.pi*t)^(-(d : ℝ)/2)*(4*Real.pi*s)^(-(d : ℝ)/2)=
      (4*Real.pi*(t+s))^(-(d : ℝ)/2)*(4*Real.pi*b)^(-(d : ℝ)/2) := by
    calc
      _ = ((4*Real.pi*t)*(4*Real.pi*s))^(-(d : ℝ)/2) :=
        (Real.mul_rpow (by positivity) (by positivity)).symm
      _ = ((4*Real.pi*(t+s))*(4*Real.pi*b))^(-(d : ℝ)/2) := by
        congr 1
        dsimp [b]
        field_simp
        <;> ring
      _ = _ := Real.mul_rpow (by positivity) (by positivity)
  change kernel d t (x-z)*kernel d s z=kernel d (t+s) x*kernel d b (z-c • x)
  unfold kernel
  calc
    _ = ((4*Real.pi*t)^(-(d : ℝ)/2)*(4*Real.pi*s)^(-(d : ℝ)/2))*
        Real.exp (-‖x-z‖^2/(4*t)+(-‖z‖^2/(4*s))) := by rw [Real.exp_add];ring
    _ = ((4*Real.pi*(t+s))^(-(d : ℝ)/2)*(4*Real.pi*b)^(-(d : ℝ)/2))*
        Real.exp (-‖x‖^2/(4*(t+s))+(-‖z-c • x‖^2/(4*b))) := by rw [hpre,he]
    _ = _ := by rw [Real.exp_add];ring

theorem kernel_semigroup (d : ℕ) {t s : ℝ} (ht : 0<t) (hs : 0<s) (x : Ambient d) :
    Integrable (fun z => kernel d t (x-z)*kernel d s z) ∧
      (∫ z,kernel d t (x-z)*kernel d s z)=kernel d (t+s) x := by
  let b : ℝ := t*s/(t+s)
  let c : Ambient d := (s/(t+s)) • x
  have hb : 0<b := div_pos (mul_pos ht hs) (add_pos ht hs)
  have heq : (fun z => kernel d t (x-z)*kernel d s z)=
      (fun z => kernel d (t+s) x*kernel d b (z-c)) :=
    funext (kernel_product_complete_square d ht hs x)
  rw [heq]
  refine ⟨(kernel_translated_integrable d hb c).const_mul _,?_⟩
  rw [integral_const_mul,kernel_translated_integral d hb c,mul_one]

end HarmonicMeasure.Heat
