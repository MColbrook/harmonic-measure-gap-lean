module

public import GradientLaplacian
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

@[expose] public section


/-! The literal C-two Kelvin Laplacian identity, and harmonicity of the
actual Kelvin transform away from the pole. Only genuine derivatives of
the given function are used; removable extension at zero is separate. -/
noncomputable section
set_option autoImplicit false
open Set Filter InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace Laplacian
namespace HarmonicMeasure.Potential

theorem contDiffAt_two_kelvinTransform (d : ℕ) {u : Euclidean d→ℝ}
    {x : Euclidean d} (hx : x≠0) (hu : ContDiffAt ℝ 2 u (unitInversion d x)) :
    ContDiffAt ℝ 2 (kelvinTransform d u) x :=
  ((kelvinWeight_contDiffAt d hx).of_le (by simp)).mul
    (hu.comp x ((unitInversion_contDiffAt d hx).of_le (by simp)))

theorem laplacian_kelvinTransform (d : ℕ) {u : Euclidean d→ℝ}
    {x : Euclidean d} (hx : x≠0) (hu : ContDiffAt ℝ 2 u (unitInversion d x)) :
    Δ (kelvinTransform d u) x=‖x‖^(-(d : ℝ)-2)*Δ u (unitInversion d x) := by
  have hi := (unitInversion_contDiffAt d hx).continuousAt
  have hpre : ∀ᶠ y in 𝓝 x,ContDiffAt ℝ 2 u (unitInversion d y) :=
    hi.eventually (hu.eventually (by norm_num))
  have he : gradient (kelvinTransform d u)=ᶠ[𝓝 x] kelvinGradientField d u (gradient u) := by
    filter_upwards [hpre,eventually_ne_nhds hx] with y hy hy0
    exact gradient_kelvinTransform_eq_field d hy0 (hy.differentiableAt (by norm_num))
  have hDiv : BMCompactPDE.classicalDivergence (gradient (kelvinTransform d u)) x=
      BMCompactPDE.classicalDivergence (kelvinGradientField d u (gradient u)) x := by
    unfold BMCompactPDE.classicalDivergence
    rw [he.fderiv_eq]
  have hG := (hu.differentiableAt (by norm_num)).hasGradientAt
  have hD := (hasFDerivAt_gradient_contDiffAt_two d hu).differentiableAt.hasFDerivAt
  rw [←classicalDivergence_gradient_eq_laplacian d (contDiffAt_two_kelvinTransform d hx hu),hDiv,
    classicalDivergence_kelvinGradientField d hx hG hD]
  change ‖x‖^(-(d : ℝ)-2)*BMCompactPDE.classicalDivergence (gradient u) (unitInversion d x)=_
  rw [classicalDivergence_gradient_eq_laplacian d hu]

theorem harmonicAt_kelvinTransform (d : ℕ) {u : Euclidean d→ℝ}
    {x : Euclidean d} (hx : x≠0) (hu : HarmonicAt u (unitInversion d x)) :
    HarmonicAt (kelvinTransform d u) x := by
  refine ⟨contDiffAt_two_kelvinTransform d hx hu.1,?_⟩
  have hi := (unitInversion_contDiffAt d hx).continuousAt
  have hpre : ∀ᶠ y in 𝓝 x,ContDiffAt ℝ 2 u (unitInversion d y) :=
    hi.eventually (hu.1.eventually (by norm_num))
  filter_upwards [hpre,hi.eventually hu.2,eventually_ne_nhds hx] with y hy hyLap hy0
  change Δ (kelvinTransform d u) y=0
  change Δ u (unitInversion d y)=0 at hyLap
  rw [laplacian_kelvinTransform d hy0 hy,hyLap,mul_zero]

theorem harmonicOnNhd_kelvinTransform (d : ℕ) {u : Euclidean d→ℝ}
    {U : Set (Euclidean d)} (hu : HarmonicOnNhd u U) :
    HarmonicOnNhd (kelvinTransform d u) ({0}ᶜ∩unitInversion d ⁻¹' U) := by
  intro x hx
  exact harmonicAt_kelvinTransform d (by simpa only [mem_compl_iff,mem_singleton_iff] using hx.1)
    (hu (unitInversion d x) hx.2)

end HarmonicMeasure.Potential
