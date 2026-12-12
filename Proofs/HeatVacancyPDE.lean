module

public import HeatPotentialPDE

@[expose] public section


/-! Literal vacancy regularity and its actual Laplacian/Hessian-trace PDE.
The operator dictionary is proved for the actual fderiv of the actual
gradient, then applied to the already constructed heat vacancy. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open HarmonicMeasure.Reduction HarmonicMeasure.Potential BMCompactPDE
open scoped Topology ContDiff ENNReal Laplacian

namespace HarmonicMeasure.Heat

theorem smooth_hessianTrace_eq_laplacian (d : ℕ) {v : Ambient d → ℝ}
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (x : Ambient d) : hessianTrace v x = Δ v x := by
  rw [hessianTrace, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin d) ℝ),
    laplacian_eq_gradient_coordinates (hv.of_le (by simp)) x]
  apply Finset.sum_congr rfl
  intro i _
  let ev : Ambient d →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i
  have hd : HasFDerivAt (fun y => gradient v y i)
      (ev ∘L fderiv ℝ (gradient v) x) x :=
    ev.hasFDerivAt.comp x ((smooth_gradient d v hv).differentiable (by simp) x).hasFDerivAt
  change inner ℝ (EuclideanSpace.basisFun (Fin d) ℝ i)
    (fderiv ℝ (gradient v) x (EuclideanSpace.basisFun (Fin d) ℝ i)) = _
  rw [real_inner_comm, EuclideanSpace.inner_basisFun_real, gradient_coordinate_eq_fderiv_basis, hd.fderiv]
  rfl

theorem vacancy_contDiff (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    {t : ℝ} (ht : 0 < t) : ContDiff ℝ (⊤ : ℕ∞) (vacancy d μ t) :=
  contDiff_const.sub (regularizedPotential_contDiff d hd μ ht K hK hμ)

theorem laplacian_vacancy_eq_density
    (d : ℕ) (hd : 3 ≤ d) (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    (hU : ∀ x, newtonianPotential d μ x ≤ 1)
    {g : Ambient d → Ambient d} (hg : MemLp g 2 volume)
    (hw : HasWeakGradientOn univ (fun x => (newtonianPotential d μ x).toReal) g)
    (hsource : ∀ φ : Ambient d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ x, φ x ∂μ) = ∫ x, inner ℝ (g x) (gradient φ x))
    {t : ℝ} (ht : 0 < t) (x : Ambient d) : Δ (vacancy d μ t) x = density d μ t x := by
  have hv : ContDiff ℝ 2 (fun y => (regularizedPotential d μ t y).toReal) :=
    (regularizedPotential_contDiff d hd μ ht K hK hμ).of_le (by simp)
  have hc : ContDiff ℝ 2 (fun _y : Ambient d => (1 : ℝ)) := contDiff_const
  have he : vacancy d μ t = (fun _y : Ambient d => (1 : ℝ)) -
      (fun y => (regularizedPotential d μ t y).toReal) := rfl
  rw [he, hc.contDiffAt.laplacian_sub hv.contDiffAt]
  simp only [laplacian_const, Pi.zero_apply, zero_sub]
  exact neg_laplacian_regularizedPotential_eq_density d hd μ K hK hμ hU hg hw hsource ht x

theorem hessianTrace_vacancy_eq_density
    (d : ℕ) (hd : 3 ≤ d) (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    (hU : ∀ x, newtonianPotential d μ x ≤ 1)
    {g : Ambient d → Ambient d} (hg : MemLp g 2 volume)
    (hw : HasWeakGradientOn univ (fun x => (newtonianPotential d μ x).toReal) g)
    (hsource : ∀ φ : Ambient d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ x, φ x ∂μ) = ∫ x, inner ℝ (g x) (gradient φ x))
    {t : ℝ} (ht : 0 < t) (x : Ambient d) :
    hessianTrace (vacancy d μ t) x = density d μ t x := by
  rw [smooth_hessianTrace_eq_laplacian d (vacancy_contDiff d hd μ K hK hμ ht) x]
  exact laplacian_vacancy_eq_density d hd μ K hK hμ hU hg hw hsource ht x


end HarmonicMeasure.Heat
