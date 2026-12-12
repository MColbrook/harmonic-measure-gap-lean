module

public import DirichletWeakPotential
public import HarmonicMeanValue

@[expose] public section


/-!
# Transport of actual local integrability and distributional harmonicity

The volume-preserving native/Hilbert dictionary is used on actual functions
and actual compact test integrals. There is no assumed equivalence of weak
solutions and no Sobolev regularity premise for the Newtonian potential.
-/

noncomputable section
open MeasureTheory Set
open scoped Laplacian

namespace HarmonicMeasure.Potential

theorem locallyIntegrable_comp_measurePreserving_homeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    [T2Space X] [T2Space Y] [LocallyCompactSpace X] [LocallyCompactSpace Y]
    {μ : Measure X} {ν : Measure Y} (e : X ≃ₜ Y) (he : MeasurePreserving e μ ν)
    {f : Y → ℝ} (hf : LocallyIntegrable f ν) : LocallyIntegrable (f ∘ e) μ := by
  rw [locallyIntegrable_iff]
  intro K hK
  have hImage : IsCompact (e '' K) := hK.image e.continuous
  have hglobal : Integrable ((e '' K).indicator f) ν :=
    MeasureTheory.IntegrableOn.integrable_indicator
      (hf.integrableOn_isCompact hImage) hImage.measurableSet
  have hcomp : Integrable (((e '' K).indicator f) ∘ e) μ :=
    (he.integrable_comp_emb e.measurableEmbedding).2 hglobal
  have heq : (((e '' K).indicator f) ∘ e) = K.indicator (f ∘ e) := by
    funext x
    by_cases hx : x ∈ K
    · have hfx : e x ∈ e '' K := mem_image_of_mem e hx
      simp only [Function.comp_apply, indicator_of_mem hx, indicator_of_mem hfx]
    · have hfx : e x ∉ e '' K := by
        rintro ⟨y, hy, hexy⟩
        exact hx ((e.injective hexy) ▸ hy)
      simp only [Function.comp_apply, indicator_of_notMem hx, indicator_of_notMem hfx]
  rw [heq] at hcomp
  exact (integrable_indicator_iff hK.measurableSet).1 hcomp

theorem locallyIntegrable_comp_toHilbert {d : ℕ} {f : PDE.HilbertVec d → ℝ}
    (hf : LocallyIntegrable f) :
    LocallyIntegrable (fun x => f (PDE.Internal.toHilbert x)) := by
  exact locallyIntegrable_comp_measurePreserving_homeomorph
    PDE.Internal.toHilbert.toHomeomorph PDE.Internal.measurePreserving_toHilbert hf

theorem native_distributional_harmonic_of_hilbert {d : ℕ} {f : PDE.HilbertVec d → ℝ}
    (hweak : ∀ φ : PDE.HilbertVec d → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ x, f x * (-Δ φ x)) = 0) :
    ∀ φ : PDE.Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ x, f (PDE.Internal.toHilbert x) * PDE.euclideanCoordLaplacian φ x) = 0 := by
  intro φ hφ hcφ
  let ψ : PDE.HilbertVec d → ℝ := φ ∘ PDE.Internal.toHilbert.symm
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.comp PDE.Internal.toHilbert.symm.contDiff
  have hcψ : HasCompactSupport ψ := hcφ.comp_homeomorph PDE.Internal.toHilbert.symm.toHomeomorph
  have hlap (x : PDE.Vec d) : Δ ψ (PDE.Internal.toHilbert x) =
      PDE.euclideanCoordLaplacian φ x :=
    PDE.Internal.laplacian_comp_toHilbert_symm_apply (hφ.of_le (by norm_num)) x
  have hn : (∫ x, f (PDE.Internal.toHilbert x) * (-PDE.euclideanCoordLaplacian φ x)) = 0 := by
    calc
      (∫ x, f (PDE.Internal.toHilbert x) * (-PDE.euclideanCoordLaplacian φ x)) =
          ∫ x, f (PDE.Internal.toHilbert x) * (-Δ ψ (PDE.Internal.toHilbert x)) := by
        simp only [hlap]
      _ = ∫ x, f x * (-Δ ψ x) :=
        PDE.Internal.measurePreserving_toHilbert.integral_comp
          PDE.Internal.toHilbert.toHomeomorph.measurableEmbedding
          (fun x : PDE.HilbertVec d => f x * (-Δ ψ x))
      _ = 0 := hweak ψ hψ hcψ
  simp only [mul_neg, integral_neg, neg_eq_zero] at hn
  exact hn

end HarmonicMeasure.Potential

