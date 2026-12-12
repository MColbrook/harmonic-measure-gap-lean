module

public import DirichletFluxSource
public import PDEFoundation.Analysis.HilbertLaplacian

@[expose] public section


/-!
# Coordinate weak gradients and the actual Euclidean Laplacian

The operator is Mathlib's coordinate-free Laplacian, not an assumed PDE field.
The diagonal iterated-derivative calculation reuses the attributed accepted
Hilbert calculus port. This file supplies the test-function dictionary needed
to compare the constructed variational source with the Newtonian weak PDE.
-/

noncomputable section
open MeasureTheory Set InnerProductSpace
open scoped Laplacian ContDiff

namespace HarmonicMeasure.Potential

theorem gradient_coordinate_eq_fderiv_basis {d : ℕ} (f : FluxSpace d → ℝ)
    (x : FluxSpace d) (i : Fin d) :
    gradient f x i = fderiv ℝ f x (EuclideanSpace.basisFun (Fin d) ℝ i) := by
  rw [← inner_gradient_left, EuclideanSpace.inner_basisFun_real]

theorem laplacian_eq_gradient_coordinates {d : ℕ} {φ : FluxSpace d → ℝ}
    (hφ : ContDiff ℝ 2 φ) (x : FluxSpace d) :
    Δ φ x = ∑ i : Fin d, gradient (fun y => gradient φ y i) x i := by
  classical
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis φ (EuclideanSpace.basisFun (Fin d) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  rw [PDE.Internal.iteratedFDeriv_two_eq_dirDeriv2 hφ x]
  change fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.basisFun (Fin d) ℝ i)) x
    (EuclideanSpace.basisFun (Fin d) ℝ i) = _
  have hi : (fun y => fderiv ℝ φ y (EuclideanSpace.basisFun (Fin d) ℝ i)) =
      (fun y => gradient φ y i) := by
    funext y
    exact (gradient_coordinate_eq_fderiv_basis φ y i).symm
  rw [hi]
  exact (gradient_coordinate_eq_fderiv_basis (fun y => gradient φ y i) x i).symm

theorem contDiff_gradient_of_smooth {d : ℕ} {φ : FluxSpace d → ℝ}
    (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (gradient φ) := by
  unfold gradient
  exact (InnerProductSpace.toDual ℝ (FluxSpace d)).symm.contDiff.comp
    (hφ.fderiv_right (by simp))

theorem smoothTest_gradient_coordinate {d : ℕ} {φ : FluxSpace d → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ) (i : Fin d) :
    BMCompactPDE.SmoothTest univ (fun y => gradient φ y i) := by
  refine ⟨?_, ?_, subset_univ _⟩
  · exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).contDiff.comp
      (contDiff_gradient_of_smooth hφ)
  · exact (BMCompactCapacityV2.gradient_hasCompactSupport hcφ).comp_left
      (g := fun z : FluxSpace d => z i) rfl

theorem real_inner_euclidean_eq_sum {d : ℕ} (x y : FluxSpace d) :
    inner ℝ x y = ∑ i : Fin d, x i * y i := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

/-- The literal weak-gradient identities imply the literal Mathlib Laplacian
pairing, with actual integrability of both sides retained. -/
theorem integral_neg_laplacian_eq_weakGradient_pairing {d : ℕ}
    {u : FluxSpace d → ℝ} {g : FluxSpace d → FluxSpace d}
    (hw : BMCompactPDE.HasWeakGradientOn univ u g)
    {φ : FluxSpace d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ) :
    Integrable (fun x => u x * (-Δ φ x)) ∧
      Integrable (fun x => inner ℝ (g x) (gradient φ x)) ∧
      (∫ x, u x * (-Δ φ x)) = ∫ x, inner ℝ (g x) (gradient φ x) := by
  classical
  have hi (i : Fin d) :
      Integrable (fun x => u x * gradient (fun y => gradient φ y i) x i) ∧
      Integrable (fun x => g x i * gradient φ x i) ∧
      (∫ x, u x * gradient (fun y => gradient φ y i) x i) =
        -(∫ x, g x i * gradient φ x i) := by
    simpa only [Measure.restrict_univ] using
      hw (fun y => gradient φ y i) (smoothTest_gradient_coordinate hφ hcφ i) i
  have hL : Integrable (fun x => ∑ i : Fin d,
      u x * gradient (fun y => gradient φ y i) x i) :=
    integrable_finsetSum Finset.univ (fun i _ => (hi i).1)
  have hR : Integrable (fun x => ∑ i : Fin d, g x i * gradient φ x i) :=
    integrable_finsetSum Finset.univ (fun i _ => (hi i).2.1)
  have hLfn : (fun x => u x * (-Δ φ x)) =
      (fun x => -(∑ i : Fin d, u x * gradient (fun y => gradient φ y i) x i)) := by
    funext x
    rw [laplacian_eq_gradient_coordinates (hφ.of_le (by simp)) x, mul_neg, Finset.mul_sum]
  have hRfn : (fun x => inner ℝ (g x) (gradient φ x)) =
      (fun x => ∑ i : Fin d, g x i * gradient φ x i) := by
    funext x
    exact real_inner_euclidean_eq_sum _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [hLfn]
    exact hL.neg
  · rw [hRfn]
    exact hR
  · calc
      (∫ x, u x * (-Δ φ x)) =
          -(∑ i : Fin d, ∫ x, u x * gradient (fun y => gradient φ y i) x i) := by
        rw [hLfn, integral_neg, integral_finsetSum Finset.univ (fun i _ => (hi i).1)]
      _ = ∑ i : Fin d, ∫ x, g x i * gradient φ x i := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [(hi i).2.2, neg_neg]
      _ = ∫ x, inner ℝ (g x) (gradient φ x) := by
        rw [hRfn, integral_finsetSum Finset.univ (fun i _ => (hi i).2.1)]

/-- Compact tests localize the actual weak-gradient relation. No global `L²`
membership of the scalar function is needed to obtain the global distribution. -/
theorem hasWeakGradientOn_univ_of_all_bounded {d : ℕ} {p : ℝ}
    {u : FluxSpace d → ℝ} {g : FluxSpace d → FluxSpace d}
    (hloc : ∀ D : Set (FluxSpace d), Bornology.IsBounded D →
      BMCompactPDE.SobolevPair p D u g) : BMCompactPDE.HasWeakGradientOn univ u g := by
  intro φ hφ i
  simp only [Measure.restrict_univ]
  obtain ⟨B, hB⟩ := hφ.2.1.isCompact.exists_bound_of_continuousOn
    (f := fun x : FluxSpace d => ‖x‖) continuous_norm.continuousOn
  let R : ℝ := |B| + 1
  let D : Set (FluxSpace d) := Metric.ball 0 R
  have hs : tsupport φ ⊆ D := by
    intro x hx
    change dist x 0 < R
    rw [dist_zero_right]
    have hb : ‖x‖ ≤ B := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hB x hx
    dsimp [R]
    linarith [le_abs_self B]
  have hD : MeasurableSet D := Metric.isOpen_ball.measurableSet
  have hweak := (hloc D Metric.isBounded_ball).2.2.2 φ ⟨hφ.1, hφ.2.1, hs⟩ i
  have hφzero (x : FluxSpace d) (hx : x ∉ D) : φ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
  have hgradzero (x : FluxSpace d) (hx : x ∉ D) : gradient φ x = 0 :=
    BMCompactCapacityV2.gradient_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
  have hLzero (x : FluxSpace d) (hx : x ∉ D) : u x * gradient φ x i = 0 := by
    rw [hgradzero x hx]
    simp
  have hRzero (x : FluxSpace d) (hx : x ∉ D) : g x i * φ x = 0 := by
    rw [hφzero x hx, mul_zero]
  have hLi : Integrable (fun x => u x * gradient φ x i) := by
    have he : D.indicator (fun x => u x * gradient φ x i) =
        (fun x => u x * gradient φ x i) := by
      funext x
      by_cases hx : x ∈ D
      · simp only [Set.indicator_of_mem hx]
      · simp only [Set.indicator_of_notMem hx, hLzero x hx]
    rw [← he]
    exact MeasureTheory.IntegrableOn.integrable_indicator hweak.1 hD
  have hRi : Integrable (fun x => g x i * φ x) := by
    have he : D.indicator (fun x => g x i * φ x) = (fun x => g x i * φ x) := by
      funext x
      by_cases hx : x ∈ D
      · simp only [Set.indicator_of_mem hx]
      · simp only [Set.indicator_of_notMem hx, hRzero x hx]
    rw [← he]
    exact MeasureTheory.IntegrableOn.integrable_indicator hweak.2.1 hD
  refine ⟨hLi, hRi, ?_⟩
  calc
    (∫ x, u x * gradient φ x i) = ∫ x in D, u x * gradient φ x i :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hLzero).symm
    _ = -(∫ x in D, g x i * φ x) := hweak.2.2
    _ = -(∫ x, g x i * φ x) := congrArg Neg.neg
      (setIntegral_eq_integral_of_forall_compl_eq_zero hRzero)

end HarmonicMeasure.Potential

