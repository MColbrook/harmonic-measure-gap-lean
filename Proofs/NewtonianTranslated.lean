module

public import NewtonianFundamentalBridge
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

@[expose] public section


/-!
# Actual translated Newtonian point sources

The operator and Lebesgue integral are transported by genuine translations.
These are prerequisites for integrating the point-source identity against
an actual finite source measure. Mathlib's iterated-derivative translation
lemma and Haar-integral translation invariance are reused explicitly.
-/

noncomputable section

open MeasureTheory Metric InnerProductSpace
open scoped Laplacian

namespace HarmonicMeasure.Potential

theorem laplacian_translate (d : ℕ) (f : Euclidean d → ℝ)
    (a x : Euclidean d) :
    Δ (fun z => f (z + a)) x = Δ f (x + a) := by
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis
      (fun z => f (z + a)) (PDE.Internal.hilbertBasis d)) x,
    congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis
      f (PDE.Internal.hilbertBasis d)) (x + a)]
  simp only [iteratedFDeriv_comp_add_right]

theorem integrable_translated_newtonianFundamental_mul (d : ℕ) (hd : 3 ≤ d)
    {h : Euclidean d → ℝ} (hh : Continuous h) (hc : HasCompactSupport h)
    (a : Euclidean d) :
    Integrable (fun y => newtonianFundamental d (y - a) * h y) := by
  have hhs : Continuous (fun z => h (z + a)) :=
    hh.comp (continuous_id.add continuous_const)
  have hcs : HasCompactSupport (fun z => h (z + a)) :=
    hc.comp_homeomorph (Homeomorph.addRight a)
  have hi := integrable_newtonianFundamental_mul d hd hhs hcs
  apply ((measurePreserving_add_right (volume : Measure (Euclidean d)) a).integrable_comp_emb
    (Homeomorph.addRight a).measurableEmbedding).mp
  change Integrable (fun z : Euclidean d =>
    newtonianFundamental d ((z + a) - a) * h (z + a))
  simpa only [add_sub_cancel_right] using hi

theorem integral_translated_newtonianFundamental_neg_laplacian
    (d : ℕ) (hd : 3 ≤ d) {g : Euclidean d → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g)
    (a : Euclidean d) :
    ∫ y, newtonianFundamental d (y - a) * (-Δ g y) = g a := by
  have hgs : ContDiff ℝ (⊤ : ℕ∞) (fun z => g (z + a)) :=
    hg.comp (contDiff_id.add contDiff_const)
  have hcs : HasCompactSupport (fun z => g (z + a)) :=
    hgc.comp_homeomorph (Homeomorph.addRight a)
  have h := integral_newtonianFundamental_neg_laplacian d hd hgs hcs
  simp only [laplacian_translate, zero_add] at h
  have hchange := integral_add_right_eq_self
    (μ := (volume : Measure (Euclidean d)))
    (fun y => newtonianFundamental d (y - a) * (-Δ g y)) a
  simp only [add_sub_cancel_right] at hchange
  rw [← hchange]
  exact h

end HarmonicMeasure.Potential

