module

public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic

@[expose] public section


/-! A genuine local C2 limit is reconstructed from actual derivative jets.
No differentiability or C2 regularity of the limiting function is assumed. -/
noncomputable section
open Filter Set
open scoped ContDiff Topology
namespace HarmonicMeasure.Annular

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem local_C2_of_uniform_derivative_jets (fₙ : ℕ → E → F) (f : E → F)
    (g : E → E →L[ℝ] F) (h : E → E →L[ℝ] (E →L[ℝ] F))
    (U : Set E) (hU : IsOpen U) (hfₙ : ∀ n,ContDiffOn ℝ 2 (fₙ n) U)
    (hf : ∀ x∈U,Tendsto (fun n => fₙ n x) atTop (𝓝 (f x)))
    (hg : TendstoUniformlyOn (fun n => fderiv ℝ (fₙ n)) g atTop U)
    (hh : TendstoUniformlyOn (fun n => fderiv ℝ (fderiv ℝ (fₙ n))) h atTop U)
    (hcont : ContinuousOn h U) :
    ContDiffOn ℝ 2 f U ∧ EqOn (fderiv ℝ f) g U ∧
      EqOn (fderiv ℝ (fderiv ℝ f)) h U := by
  have hD (n : ℕ) (x : E) (hx : x∈U) :
      HasFDerivAt (fₙ n) (fderiv ℝ (fₙ n) x) x :=
    (((hfₙ n x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
  have hDD (n : ℕ) (x : E) (hx : x∈U) :
      HasFDerivAt (fderiv ℝ (fₙ n)) (fderiv ℝ (fderiv ℝ (fₙ n)) x) x := by
    have hc : ContDiffAt ℝ 1 (fderiv ℝ (fₙ n)) x :=
      ((hfₙ n x hx).contDiffAt (hU.mem_nhds hx)).fderiv_right (by norm_num)
    exact (hc.differentiableAt (by norm_num)).hasFDerivAt
  have hF (x : E) (hx : x∈U) : HasFDerivAt f (g x) x :=
    hasFDerivAt_of_tendstoUniformlyOn hU hg hD hf hx
  have hG (x : E) (hx : x∈U) : HasFDerivAt g (h x) x :=
    hasFDerivAt_of_tendstoUniformlyOn hU hh hDD (fun x hx => hg.tendsto_at hx) hx
  have hEqF : EqOn (fderiv ℝ f) g U := fun x hx => (hF x hx).fderiv
  have hEqG : EqOn (fderiv ℝ g) h U := fun x hx => (hG x hx).fderiv
  have hG1 : ContDiffOn ℝ 1 g U := by
    apply (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hU).mpr
    refine ⟨fun x hx => (hG x hx).differentiableAt.differentiableWithinAt,by norm_num,?_⟩
    rw [contDiffOn_zero]
    exact (continuousOn_congr hEqG).mpr hcont
  have hF2 : ContDiffOn ℝ 2 f U := by
    apply (contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) hU).mpr
    refine ⟨fun x hx => (hF x hx).differentiableAt.differentiableWithinAt,by norm_num,?_⟩
    exact (contDiffOn_congr hEqF).mpr hG1
  refine ⟨hF2,hEqF,?_⟩
  intro x hx
  have he : fderiv ℝ f=ᶠ[𝓝 x]g := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hEqF hy
  exact he.fderiv_eq.trans (hEqG hx)

end HarmonicMeasure.Annular
