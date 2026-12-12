module

public import ParaboloidBasics
public import HarmonicMeasure.ContactGeometry.HessianCalculus

@[expose] public section


/-! Genuine supporting-paraboloid contact tests and a covering map.
Every point of the target has an actual global maximizer. The first and
second derivative tests imply the exact admissibility inequalities. -/
noncomputable section
open Filter MeasureTheory Set InnerProductSpace
open HarmonicMeasure.Reduction
open scoped Topology ContDiff InnerProductSpace
namespace HarmonicMeasure.Contact

def paraboloidMap (d : ℕ) (v : Ambient d → ℝ) (α : ℝ) (x : Ambient d) : Ambient d :=
  x-α⁻¹ • gradient v x

def paraboloidAdmissible (d : ℕ) (v : Ambient d → ℝ) (α : ℝ) : Set (Ambient d) :=
  {x | (∀ a : Ambient d,inner ℝ a (rawHessian v x a)≤α*‖a‖^2) ∧ energyWeight v x≤2*α}

theorem paraboloid_maximum_tests (d : ℕ) (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v)
    (hpos : ∀ x,0<v x) {α : ℝ} (hα : 0<α) (p x : Ambient d)
    (hmax : IsMaxOn (parabolaValue d v α p) univ x) :
    gradient v x=α • (x-p) ∧ x∈paraboloidAdmissible d v α := by
  have hm : IsLocalMax (parabolaValue d v α p) x :=
    Eventually.of_forall fun y => hmax (mem_univ y)
  have hφ := parabolaValue_contDiff d v hv α p
  have hd0 := hm.hasFDerivAt_eq_zero ((hφ.differentiable (by simp) x).hasFDerivAt)
  have hgzero : gradient (parabolaValue d v α p) x=0 := by
    unfold gradient
    rw [hd0,map_zero]
  have hgrad : gradient v x=α • (x-p) := by
    have he := parabolaValue_gradient d v hv α p x
    rw [hgzero] at he
    exact sub_eq_zero.mp he.symm
  refine ⟨hgrad,?_,?_⟩
  · intro a
    have h := localMax_hessian_quadratic_nonpos d (parabolaValue d v α p) hφ x hm a
    rw [parabolaValue_rawHessian d v hv α p x] at h
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at h
    linarith
  · have hc := hmax (mem_univ p)
    change v p-(α/2)*‖p-p‖^2≤v x-(α/2)*‖x-p‖^2 at hc
    simp only [sub_self,norm_zero,zero_pow (by decide : (2 : ℕ)≠0),mul_zero,sub_zero] at hc
    have hb : (α/2)*‖x-p‖^2≤v x := by linarith [(hpos p).le]
    have hb' := mul_le_mul_of_nonneg_left hb (by positivity : 0≤2*α)
    have he : (2*α)*((α/2)*‖x-p‖^2)=α^2*‖x-p‖^2 := by ring
    rw [he] at hb'
    have hgNorm : ‖gradient v x‖^2=α^2*‖x-p‖^2 := by
      rw [hgrad,norm_smul,Real.norm_eq_abs,abs_of_pos hα,mul_pow]
    change ‖gradient v x‖^2/v x≤2*α
    apply (div_le_iff₀ (hpos x)).mpr
    rw [hgNorm]
    exact hb'

theorem paraboloidMap_image_admissible (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x,0<v x) (P : ℝ) (hP : 0≤P)
    (hbound : ∀ x,v x≤P) {α : ℝ} (hα : 0<α) :
    paraboloidMap d v α '' paraboloidAdmissible d v α=univ := by
  apply Subset.antisymm (subset_univ _)
  intro p _
  obtain ⟨x,hmax⟩ := exists_parabola_maximizer d v hv.continuous P hP (fun x => (hpos x).le) hbound hα p
  obtain ⟨hgrad,hS⟩ := paraboloid_maximum_tests d v hv hpos hα p x hmax
  refine ⟨x,hS,?_⟩
  rw [paraboloidMap,hgrad,smul_smul,inv_mul_cancel₀ hα.ne',one_smul]
  abel

theorem paraboloidMap_hasFDerivAt (d : ℕ) (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v)
    (α : ℝ) (x : Ambient d) :
    HasFDerivAt (paraboloidMap d v α) (1-α⁻¹ • rawHessian v x) x :=
  (hasFDerivAt_id x).sub (((smooth_gradient d v hv).differentiable (by simp) x).hasFDerivAt.const_smul α⁻¹)

theorem paraboloidMap_continuous (d : ℕ) (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) (α : ℝ) :
    Continuous (paraboloidMap d v α) :=
  continuous_iff_continuousAt.mpr fun x => (paraboloidMap_hasFDerivAt d v hv α x).continuousAt

theorem isClosed_paraboloidAdmissible (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x,0<v x) (α : ℝ) : IsClosed (paraboloidAdmissible d v α) := by
  have hQ (a : Ambient d) : IsClosed {x | inner ℝ a (rawHessian v x a)≤α*‖a‖^2} :=
    isClosed_le (continuous_const.inner (𝕜 := ℝ)
      ((smooth_rawHessian_continuous d v hv).clm_apply continuous_const)) continuous_const
  have hAll : IsClosed {x | ∀ a : Ambient d,inner ℝ a (rawHessian v x a)≤α*‖a‖^2} := by
    have heq : {x | ∀ a : Ambient d,inner ℝ a (rawHessian v x a)≤α*‖a‖^2}=
        ⋂ a : Ambient d,{x | inner ℝ a (rawHessian v x a)≤α*‖a‖^2} := by ext x;simp only [mem_setOf_eq,mem_iInter]
    rw [heq]
    exact isClosed_iInter hQ
  change IsClosed ({x | ∀ a : Ambient d,inner ℝ a (rawHessian v x a)≤α*‖a‖^2}∩{x | energyWeight v x≤2*α})
  exact hAll.inter (isClosed_le (smooth_energyWeight_continuous d v hv hpos) continuous_const)

end HarmonicMeasure.Contact
