module

public import LocalCriticalSet
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

@[expose] public section


/-! Actual gradient/Hessian regularity and Hessian vanishing on critical
points of a locally C2 function, on a genuine compact annular subset.
No global smooth extension of the limiting harmonic function is required. -/
noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace
namespace HarmonicMeasure.Contact

theorem localC2_gradient_contDiffOn (d : ℕ) (v : Ambient d → ℝ) (U : Set (Ambient d))
    (hU : IsOpen U) (hv : ContDiffOn ℝ 2 v U) : ContDiffOn ℝ 1 (gradient v) U := by
  intro x hx
  have hvAt := (hv x hx).contDiffAt (hU.mem_nhds hx)
  have hD : ContDiffAt ℝ 1 (fderiv ℝ v) x := hvAt.fderiv_right (by norm_num)
  have hG : ContDiffAt ℝ 1 (gradient v) x := by
    change ContDiffAt ℝ 1 (fun y => (InnerProductSpace.toDual ℝ (Ambient d)).symm (fderiv ℝ v y)) x
    exact (InnerProductSpace.toDual ℝ (Ambient d)).symm.contDiff.contDiffAt.comp x hD
  exact hG.contDiffWithinAt

theorem localC2_rawHessian_continuousOn (d : ℕ) (v : Ambient d → ℝ) (U : Set (Ambient d))
    (hU : IsOpen U) (hv : ContDiffOn ℝ 2 v U) : ContinuousOn (rawHessian v) U := by
  intro x hx
  have hG := ((localC2_gradient_contDiffOn d v U hU hv) x hx).contDiffAt (hU.mem_nhds hx)
  have hH : ContDiffAt ℝ 0 (rawHessian v) x := hG.fderiv_right (by norm_num)
  exact hH.continuousAt.continuousWithinAt

theorem ae_rawHessian_zero_on_critical_compact (d : ℕ) (v : Ambient d → ℝ)
    (U K : Set (Ambient d)) (hU : IsOpen U) (hK : IsCompact K) (hKU : K⊆U)
    (hv : ContDiffOn ℝ 2 v U) :
    ∀ᵐ x : Ambient d ∂volume,x∈K → gradient v x=0 → rawHessian v x=0 :=
  ae_fderiv_zero_on_compact_zero_set volume hU hK hKU (localC2_gradient_contDiffOn d v U hU hv)

theorem arbitrary_gradient_measurable (d : ℕ) (v : Ambient d → ℝ) : Measurable (gradient v) := by
  letI : MeasurableSpace (Ambient d →L[ℝ] ℝ) := borel _
  letI : BorelSpace (Ambient d →L[ℝ] ℝ) := ⟨rfl⟩
  change Measurable (fun x => (InnerProductSpace.toDual ℝ (Ambient d)).symm (fderiv ℝ v x))
  exact (InnerProductSpace.toDual ℝ (Ambient d)).symm.continuous.measurable.comp (measurable_fderiv ℝ v)

theorem arbitrary_rawHessian_norm_measurable (d : ℕ) (v : Ambient d → ℝ) :
    Measurable (fun x => ‖rawHessian v x‖) := by
  letI : MeasurableSpace (Ambient d →L[ℝ] Ambient d) := borel _
  letI : BorelSpace (Ambient d →L[ℝ] Ambient d) := ⟨rfl⟩
  exact (measurable_fderiv ℝ (gradient v)).norm

end HarmonicMeasure.Contact
