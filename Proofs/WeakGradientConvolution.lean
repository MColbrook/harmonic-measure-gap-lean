module

public import RootWeakMollification
public import RootLpMollification
public import DirichletRepresentation

@[expose] public section


/-!
# Actual weak-gradient convolution for a homogeneous Dirichlet function

The coordinate proof is adapted from Murat Akman's MIT-licensed
`RootWeakMollification.lean`, pinned commit
e2a5ea98194ce82d5828af6a5d0651c001d30e9b. The original argument used global
Sobolev membership only to obtain scalar local L1 and vector local L1.
Here scalar local L1, an actual global L2 weak field, and the actual
distributional gradient equation are supplied directly, as proved for the
homogeneous Newtonian representative. Global scalar L2 is not assumed.
The coordinate integral proof is retained. The genuine finite-L2 approximate
identity is reused from the same attributed port's `RootLpMollification`.
-/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped Topology ContDiff Convolution ENNReal

namespace HarmonicMeasure.Potential
open BMCompactPDE

theorem gradient_convolution_eq_of_memLp_weakGradient {d : ℕ}
    {u : FluxSpace d → ℝ} {g : FluxSpace d → FluxSpace d}
    (hul : LocallyIntegrable u volume) (hgm : MemLp g 2 volume)
    (hu : HasWeakGradientOn univ u g) {ρ : FluxSpace d → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) :
    gradient (ρ ⋆[lsmul ℝ ℝ, volume] u) = ρ ⋆[lsmul ℝ ℝ, volume] g := by
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hρd := hρ.differentiable (by simp)
  funext x
  apply PiLp.ext
  intro i
  let ψ : FluxSpace d → ℝ := fun y => ρ (x - y)
  have hψ : SmoothTest univ ψ := by
    refine ⟨hρ.comp (contDiff_const.sub contDiff_id), ?_, subset_univ _⟩
    simpa only [ψ, Function.comp_def, Homeomorph.trans_apply,
      Homeomorph.coe_addLeft, Homeomorph.coe_neg, sub_eq_add_neg] using
      hc.comp_homeomorph ((Homeomorph.neg (FluxSpace d)).trans (Homeomorph.addLeft x))
  have he := (hu ψ hψ i).2.2
  simp only [Measure.restrict_univ] at he
  have hgψ (y : FluxSpace d) : gradient ψ y i = -gradient ρ (x - y) i := by
    simpa only [ψ, PiLp.neg_apply] using congrArg (fun z : FluxSpace d => z i)
      (gradient_comp_const_sub_actual hρd x y)
  simp only [hgψ, mul_neg, integral_neg] at he
  have he' := neg_injective he
  rw [gradient_scalar_convolution_coordinate hul hρ hc]
  rw [convolution, eval_integral_piLp]
  · change (∫ y, u y * gradient ρ (x - y) i) = ∫ y, ρ y * g (x - y) i
    rw [he']
    have hswap := convolution_lsmul_swap (f := ρ) (g := fun y => g y i)
      (μ := volume) (x := x)
    change (∫ y, g y i * ρ (x - y)) = _
    simpa only [convolution, lsmul_apply, smul_eq_mul, mul_comm] using hswap.symm
  · intro j
    exact (hc.convolutionExists_left (lsmul ℝ ℝ) hρ.continuous
      ((memLp_coordinate hgm j).locallyIntegrable hp) x).integrable

theorem tendsto_mollified_weakGradient_L2 {d : ℕ}
    {u : FluxSpace d → ℝ} {g : FluxSpace d → FluxSpace d}
    (hul : LocallyIntegrable u volume) (hg : MemLp g 2 volume)
    (hweak : HasWeakGradientOn univ u g)
    {b : ℕ → ContDiffBump (0 : FluxSpace d)}
    (hb : Tendsto (fun j => (b j).rOut) atTop (𝓝 0))
    {R : ℝ} (hR : 0 ≤ R) (hbR : ∀ j, (b j).rOut ≤ R) :
    Tendsto (fun j => eLpNorm
      (fun x => gradient (normalizedMollify (b j) u) x - g x) 2 volume) atTop (𝓝 0) := by
  have he (j : ℕ) : gradient (normalizedMollify (b j) u) = normalizedMollify (b j) g :=
    gradient_convolution_eq_of_memLp_weakGradient hul hg hweak
      (b j).contDiff_normed (b j).hasCompactSupport_normed
  have h := tendsto_eLpNorm_mollify_sub_of_memLp (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hb hR hbR hg
  simp_rw [he]
  change Tendsto (fun j => eLpNorm (normalizedMollify (b j) g - g) 2 volume) atTop (𝓝 0)
  exact h

theorem normalizedMollify_bounds_of_bounds {d : ℕ} {u : FluxSpace d → ℝ}
    (hu : LocallyIntegrable u volume) (hbound : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (b : ContDiffBump (0 : FluxSpace d)) (x : FluxSpace d) :
    0 ≤ normalizedMollify b u x ∧ normalizedMollify b u x ≤ 1 := by
  have hbi : Integrable (b.normed volume) :=
    b.continuous_normed.integrable_of_hasCompactSupport b.hasCompactSupport_normed
  have hi : Integrable (fun y => b.normed volume y * u (x - y)) :=
    ((b.hasCompactSupport_normed (μ := volume)).convolutionExists_left (μ := volume)
      (lsmul ℝ ℝ) b.continuous_normed hu x).integrable
  change 0 ≤ (∫ y, b.normed volume y * u (x - y)) ∧
    (∫ y, b.normed volume y * u (x - y)) ≤ 1
  refine ⟨integral_nonneg (fun y => mul_nonneg (b.nonneg_normed y) (hbound (x - y)).1), ?_⟩
  calc
    (∫ y, b.normed volume y * u (x - y)) ≤ ∫ y, b.normed volume y :=
      integral_mono hi hbi (fun y =>
        (mul_le_mul_of_nonneg_left (hbound (x - y)).2 (b.nonneg_normed y)).trans_eq (mul_one _))
    _ = 1 := b.integral_normed

end HarmonicMeasure.Potential

