module

public import GaussianWeakGradient
public import CutoffBoundaryFlux

@[expose] public section


/-! Literal square-energy contraction for the actual heat vacancy.
The source datum has its genuine L2 weak gradient; Gaussian Young
contraction then bounds the actual integral of the classical gradient.
No source equation or energy bound is assumed as a surrogate conclusion. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open HarmonicMeasure.Reduction HarmonicMeasure.Potential BMCompactPDE
open scoped Topology ContDiff ENNReal Convolution

namespace HarmonicMeasure.Heat

theorem gradient_vacancy_eq_neg_gradient_regularizedPotential
    (d : ℕ) (hd : 3 ≤ d) (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    {t : ℝ} (ht : 0 < t) :
    gradient (vacancy d μ t) =
      -gradient (fun x => (regularizedPotential d μ t x).toReal) := by
  funext x
  have h := gradient_fun_sub (differentiable_const (1 : ℝ))
    ((regularizedPotential_contDiff d hd μ ht K hK hμ).differentiable (by simp)) x
  change gradient (vacancy d μ t) x =
    gradient (fun _y : Ambient d => (1 : ℝ)) x -
      gradient (fun y => (regularizedPotential d μ t y).toReal) x at h
  simpa only [gradient, fderiv_const_apply, map_zero, zero_sub, Pi.neg_apply] using h

theorem memLp_gradient_vacancy
    (d : ℕ) (hd : 3 ≤ d) (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    (hU : ∀ x, newtonianPotential d μ x ≤ 1)
    {g : Ambient d → Ambient d} (hg : MemLp g 2 volume)
    (hw : HasWeakGradientOn univ (fun x => (newtonianPotential d μ x).toReal) g)
    {t : ℝ} (ht : 0 < t) : MemLp (gradient (vacancy d μ t)) 2 volume := by
  rw [gradient_vacancy_eq_neg_gradient_regularizedPotential d hd μ K hK hμ ht]
  exact (memLp_gradient_regularizedPotential d hd μ hU hg hw ht).neg

theorem integral_sq_gradient_vacancy_le
    (d : ℕ) (hd : 3 ≤ d) (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    (hU : ∀ x, newtonianPotential d μ x ≤ 1)
    {g : Ambient d → Ambient d} (hg : MemLp g 2 volume)
    (hw : HasWeakGradientOn univ (fun x => (newtonianPotential d μ x).toReal) g)
    {t : ℝ} (ht : 0 < t) :
    (∫ x, ‖gradient (vacancy d μ t) x‖ ^ 2) ≤ ∫ x, ‖g x‖ ^ 2 := by
  have hT := memLp_gradient_regularizedPotential d hd μ hU hg hw ht
  have hC : eLpNorm (gradient (fun x => (regularizedPotential d μ t x).toReal)) 2 volume ≤
      eLpNorm g 2 volume := by
    rw [gradient_regularizedPotential_eq_heat_weakGradient d hd μ hU hg hw ht]
    exact eLpNorm_heat_convolution_le d hg ht
  have hn : ‖hT.toLp (gradient (fun x => (regularizedPotential d μ t x).toReal))‖ ≤
      ‖hg.toLp g‖ := by
    rw [Lp.norm_toLp _ hT, Lp.norm_toLp _ hg]
    exact ENNReal.toReal_mono hg.eLpNorm_ne_top hC
  rw [gradient_vacancy_eq_neg_gradient_regularizedPotential d hd μ K hK hμ ht]
  simp only [Pi.neg_apply, norm_neg]
  rw [←norm_sq_toLp_eq_integral hT, ←norm_sq_toLp_eq_integral hg]
  exact pow_le_pow_left₀ (norm_nonneg _) hn 2


end HarmonicMeasure.Heat
