module

public import HarmonicMeasure.CriticalSet
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section


/-! Local C1 critical-set derivative vanishing on a genuine compact subset
of an open domain. A finite cover by actual local Lipschitz neighborhoods
reduces to Mathlib Rademacher and the existing pointwise zero-norm lemma.
No critical-null or Hessian-vanishing premise is inserted. -/
noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace
namespace HarmonicMeasure.Contact

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [MeasurableSpace E] [BorelSpace E]

theorem ae_fderiv_zero_on_compact_zero_set (μ : Measure E) [IsAddHaarMeasure μ]
    {f : E → F} {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K⊆U)
    (hf : ContDiffOn ℝ 1 f U) :
    ∀ᵐ x ∂μ,x∈K → f x=0 → fderiv ℝ f x=0 := by
  classical
  have hLocal (x : K) : ∃ C : NNReal,∃ r : ℝ,0<r ∧ LipschitzOnWith C f (Metric.ball (x : E) r) := by
    have hxU := hKU x.2
    have hx := (hf x hxU).contDiffAt (hU.mem_nhds hxU)
    obtain ⟨C,s,hs,hLip⟩ := hx.exists_lipschitzOnWith
    obtain ⟨r,hr,hbr⟩ := Metric.mem_nhds_iff.mp hs
    exact ⟨C,r,hr,hLip.mono hbr⟩
  choose C r hr hLip using hLocal
  have hCover : K⊆⋃ x : K,Metric.ball (x : E) (r x) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (hr ⟨x,hx⟩)⟩
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover (fun x : K => Metric.ball (x : E) (r x))
    (fun _ => Metric.isOpen_ball) hCover
  have hEach (i : t) : ∀ᵐ x ∂μ,x∈Metric.ball (i.1 : E) (r i.1) →
      DifferentiableAt ℝ (fun y => ‖f y‖) x := by
    have hNLip : LipschitzOnWith (C i.1) (fun y => ‖f y‖) (Metric.ball (i.1 : E) (r i.1)) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro a ha b hb
      rw [Real.dist_eq]
      have hAB : ‖f a-f b‖≤(C i.1 : ℝ)*dist a b := by
        simpa only [dist_eq_norm] using (lipschitzOnWith_iff_dist_le_mul.mp (hLip i.1) a ha b hb)
      exact (abs_norm_sub_norm_le (f a) (f b)).trans hAB
    filter_upwards [hNLip.ae_differentiableWithinAt_of_mem (μ := μ)] with x hx hxB
    exact (hx hxB).differentiableAt (Metric.isOpen_ball.mem_nhds hxB)
  have hAll : ∀ᵐ x ∂μ,∀ i : t,x∈Metric.ball (i.1 : E) (r i.1) →
      DifferentiableAt ℝ (fun y => ‖f y‖) x := ae_all_iff.mpr hEach
  filter_upwards [hAll] with x hx hxK hfx
  obtain ⟨i,hxi⟩ := mem_iUnion.mp (ht hxK)
  obtain ⟨hi,hxB⟩ := mem_iUnion.mp hxi
  exact fderiv_zero_of_differentiable_norm_at_zero hfx (hx ⟨i,hi⟩ hxB)

end HarmonicMeasure.Contact
