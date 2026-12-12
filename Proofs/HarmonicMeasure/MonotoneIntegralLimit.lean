module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section


/-! Finite real integrability from a genuine monotone limit and a finite limit
of actual integrals. This reuses Mathlib's kernel-checked Lebesgue and Bochner
monotone-convergence theorems; no integrability of the limit is assumed. -/
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace HarmonicMeasure

theorem integrable_limit_of_monotone_integral_limit {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : ℕ → X → ℝ) (F : X → ℝ) (L : ℝ)
    (hf : ∀ n,Integrable (f n) μ) (hf0 : ∀ n,0≤ᵐ[μ] f n)
    (hmono : ∀ᵐ x ∂μ,Monotone (fun n => f n x))
    (hpoint : ∀ᵐ x ∂μ,Tendsto (fun n => f n x) atTop (𝓝 (F x)))
    (hFmeas : AEStronglyMeasurable F μ)
    (hint : Tendsto (fun n => ∫ x,f n x ∂μ) atTop (𝓝 L)) :
    Integrable F μ ∧ ∫ x,F x ∂μ=L := by
  have hF0 : 0≤ᵐ[μ] F := by
    filter_upwards [hpoint,ae_all_iff.mpr hf0] with x hx hx0
    exact ge_of_tendsto hx (Filter.Eventually.of_forall hx0)
  have hlin := lintegral_tendsto_of_tendsto_of_monotone
    (fun n => (hf n).aemeasurable.ennreal_ofReal)
    (hmono.mono (fun x hx n m hnm => ENNReal.ofReal_le_ofReal (hx hnm)))
    (hpoint.mono (fun x hx => (ENNReal.continuous_ofReal.tendsto _).comp hx))
  have heqFn (n : ℕ) : (∫⁻ x,ENNReal.ofReal (f n x) ∂μ)=ENNReal.ofReal (∫ x,f n x ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (hf n) (hf0 n)).symm
  have hreal : Tendsto (fun n => ∫⁻ x,ENNReal.ofReal (f n x) ∂μ) atTop (𝓝 (ENNReal.ofReal L)) := by
    simp_rw [heqFn]
    exact (ENNReal.continuous_ofReal.tendsto _).comp hint
  have heq : (∫⁻ x,ENNReal.ofReal (F x) ∂μ)=ENNReal.ofReal L := tendsto_nhds_unique hlin hreal
  have hInt : Integrable F μ := ⟨hFmeas,(hasFiniteIntegral_iff_ofReal hF0).mpr (by rw [heq];exact ENNReal.ofReal_lt_top)⟩
  have hconv := integral_tendsto_of_tendsto_of_monotone hf hInt hmono hpoint
  exact ⟨hInt,tendsto_nhds_unique hconv hint⟩

end HarmonicMeasure
