module

public import ActualRadialIntegrability
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Algebra.Group.Pointwise

@[expose] public section


/-! The cutoff shift is supported near the literal derivative support of
psi. Constancy on balls outside this compact set is proved by the mean
value inequality, rather than inserted as a desired integral estimate. -/
noncomputable section
open Set Filter MeasureTheory
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace Pointwise
namespace HarmonicMeasure.Contact

def cutoffTransitionRegion (d : ℕ) (ψ : Ambient d → ℝ) : Set (Ambient d) :=
  tsupport (fderiv ℝ ψ)+Metric.closedBall 0 1

theorem cutoffTransitionRegion_isCompact (d : ℕ) (ψ : Ambient d → ℝ)
    (hψ : HasCompactSupport ψ) : IsCompact (cutoffTransitionRegion d ψ) :=
  (hψ.fderiv (𝕜 := ℝ)).isCompact.add (isCompact_closedBall 0 1)

theorem cutoff_constant_on_unitBall_outside_transition (d : ℕ) (ψ : Ambient d → ℝ)
    (hψ : ContDiff ℝ 1 ψ) (x : Ambient d) (hx : x∉cutoffTransitionRegion d ψ)
    (y : Ambient d) (hy : y∈Metric.closedBall x 1) : ψ y=ψ x := by
  have hZero : ∀ z∈Metric.closedBall x 1, fderiv ℝ ψ z=0 := by
    intro z hz
    by_contra hn
    apply hx
    refine ⟨z,subset_closure hn,x-z,?_,?_⟩
    · simpa only [Metric.mem_closedBall,dist_eq_norm,sub_zero,norm_sub_rev] using hz
    · abel
  have hN := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z (_ : z∈Metric.closedBall x 1) => hψ.differentiable_one z)
    (fun z hz => by rw [hZero z hz,norm_zero]) (convex_closedBall x 1)
    (Metric.mem_closedBall_self (by norm_num : (0 : ℝ)≤1)) hy
  have he : ψ y-ψ x=0 := norm_eq_zero.mp (le_antisymm (by simpa using hN) (norm_nonneg _))
  exact sub_eq_zero.mp he

theorem normalMap_norm_le_one (d : ℕ) (v : Ambient d → ℝ) (x : Ambient d) :
    ‖normalMap d v x‖≤1 := by
  by_cases hg : gradient v x=0
  · simp [normalMap,unitGradient,hg]
  · exact (unitGradient_norm_eq_one d (gradient v x) hg).le

theorem contactMap_mem_unitBall (d : ℕ) (v : Ambient d → ℝ) (x : Ambient d)
    {r : ℝ} (hr : 0≤r) (hr1 : r≤1) : contactMap d v r x∈Metric.closedBall x 1 := by
  have he : contactMap d v r x-x=-(r • normalMap d v x) := by unfold contactMap;abel
  rw [Metric.mem_closedBall,dist_eq_norm,he,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
  exact (mul_le_mul_of_nonneg_left (normalMap_norm_le_one d v x) hr).trans (by simpa using hr1)

theorem cutoff_shift_zero_outside_transition (d : ℕ) (v ψ : Ambient d → ℝ)
    (hψ : ContDiff ℝ 1 ψ) (x : Ambient d) (hx : x∉cutoffTransitionRegion d ψ)
    {r : ℝ} (hr : 0≤r) (hr1 : r≤1) : ψ (contactMap d v r x)=ψ x :=
  cutoff_constant_on_unitBall_outside_transition d ψ hψ x hx _
    (contactMap_mem_unitBall d v x hr hr1)

end HarmonicMeasure.Contact
