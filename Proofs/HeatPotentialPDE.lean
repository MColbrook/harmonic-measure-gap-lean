module

public import HeatL2Differentiation
public import NoncompactSourceTest
public import HeatPositivity

@[expose] public section


/-! The literal heat PDE for the actual bounded Newtonian source.
The genuine source equation is tested against an actual Gaussian using the
proved noncompact-test extension. L2 Gaussian differentiation identifies
the actual coordinate Laplacian, with signs transported to Mathlib's
coordinate-free Laplacian. No heat-PDE field is assumed. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap
open HarmonicMeasure.Reduction HarmonicMeasure.Potential BMCompactPDE
open scoped Topology ContDiff ENNReal Convolution Laplacian

namespace HarmonicMeasure.Heat

theorem heat_convolution_coordinate_eq_realHeat (d : ℕ)
    {g : Ambient d → Ambient d} (hg : MemLp g 2 volume)
    {t : ℝ} (ht : 0 < t) (i : Fin d) :
    (fun x => (kernel d t ⋆[lsmul ℝ ℝ, volume] g) x i) =
      realHeat d t (fun y => g y i) := by
  funext x
  rw [convolution, eval_integral_piLp]
  · change (∫ y, kernel d t y * g (x - y) i) = ∫ y, kernel d t (x - y) * g y i
    have hswap := convolution_lsmul_swap (f := kernel d t) (g := fun y => g y i)
      (μ := volume) (x := x)
    simpa only [convolution, lsmul_apply, smul_eq_mul, mul_comm] using hswap
  · intro j
    exact ((ConvolutionExists.of_memLp_memLp (lsmul ℝ ℝ)
      (kernel_memLp_two d ht) (memLp_coordinate hg j)) x).integrable

theorem density_eq_neg_gradient_pairing (d : ℕ)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    {g : Ambient d → Ambient d} (hg : MemLp g 2 volume)
    (hsource : ∀ φ : Ambient d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ x, φ x ∂μ) = ∫ x, inner ℝ (g x) (gradient φ x))
    {t : ℝ} (ht : 0 < t) (x : Ambient d) :
    density d μ t x = -(∫ y, inner ℝ (g y) (gradient (kernel d t) (x - y))) := by
  let φ : Ambient d → ℝ := fun y => kernel d t (x - y)
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ :=
    (kernel_contDiff d t).comp (contDiff_const.sub contDiff_id)
  have hφi : Integrable φ μ := kernel_integrable_finite_measure d μ ht x
  have hφm : MemLp φ 2 volume :=
    (kernel_memLp_two d ht).comp_measurePreserving (volume.measurePreserving_sub_left x)
  have hφgrad (y : Ambient d) : gradient φ y = -gradient (kernel d t) (x - y) :=
    gradient_comp_const_sub_actual ((kernel_contDiff d t).differentiable (by simp)) x y
  have hφg : MemLp (gradient φ) 2 volume := by
    have he : gradient φ = fun y => -gradient (kernel d t) (x - y) := funext hφgrad
    rw [he]
    exact (kernel_gradient_reflected_memLp_two d ht x).neg
  have h := integral_source_noncompact_test μ hg hsource hφ hφi hφm hφg
  change density d μ t x = ∫ y, inner ℝ (g y) (gradient φ y) at h
  simpa only [hφgrad, inner_neg_right, integral_neg] using h

theorem neg_laplacian_regularizedPotential_eq_density
    (d : ℕ) (hd : 3 ≤ d) (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    (hU : ∀ x, newtonianPotential d μ x ≤ 1)
    {g : Ambient d → Ambient d} (hg : MemLp g 2 volume)
    (hw : HasWeakGradientOn univ (fun x => (newtonianPotential d μ x).toReal) g)
    (hsource : ∀ φ : Ambient d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ x, φ x ∂μ) = ∫ x, inner ℝ (g x) (gradient φ x))
    {t : ℝ} (ht : 0 < t) (x : Ambient d) :
    -Δ (fun y => (regularizedPotential d μ t y).toReal) x = density d μ t x := by
  let v : Ambient d → ℝ := fun y => (regularizedPotential d μ t y).toReal
  have hv : ContDiff ℝ 2 v := (regularizedPotential_contDiff d hd μ ht K hK hμ).of_le (by simp)
  have hcoord (i : Fin d) : (fun y => gradient v y i) = realHeat d t (fun y => g y i) := by
    rw [show gradient v = kernel d t ⋆[lsmul ℝ ℝ, volume] g from
      gradient_regularizedPotential_eq_heat_weakGradient d hd μ hU hg hw ht]
    exact heat_convolution_coordinate_eq_realHeat d hg ht i
  have hder (i : Fin d) : gradient (fun y => gradient v y i) x i =
      ∫ y, g y i * gradient (kernel d t) (x - y) i := by
    rw [hcoord i, gradient_coordinate_eq_fderiv_basis,
      (realHeat_hasFDerivAt_memLp_two d ht (memLp_coordinate hg i) x).fderiv,
      ContinuousLinearMap.integral_apply
        (realHeat_derivative_integrable_memLp_two d ht (memLp_coordinate hg i) x)]
    simp only [smul_apply, smul_eq_mul]
    simp_rw [←gradient_coordinate_eq_fderiv_basis (kernel d t)]
  have hL : Δ v x = ∫ y, inner ℝ (g y) (gradient (kernel d t) (x - y)) := by
    rw [laplacian_eq_gradient_coordinates hv x]
    simp_rw [hder]
    have hInt (i : Fin d) :
        Integrable (fun y : Ambient d => g y i * gradient (kernel d t) (x - y) i) volume :=
      memLp_one_iff_integrable.mp ((memLp_coordinate hg i).mul
        (memLp_coordinate (kernel_gradient_reflected_memLp_two d ht x) i))
    rw [←integral_finsetSum Finset.univ (fun i _ => hInt i)]
    apply integral_congr_ae
    exact ae_of_all _ fun y => (real_inner_euclidean_eq_sum (g y) (gradient (kernel d t) (x - y))).symm
  have hsource' := density_eq_neg_gradient_pairing d μ hg hsource ht x
  change -Δ v x = density d μ t x
  rw [hL]
  exact hsource'.symm


end HarmonicMeasure.Heat
