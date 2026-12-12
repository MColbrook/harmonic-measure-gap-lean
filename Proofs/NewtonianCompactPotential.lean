module

public import NewtonianRepresentative

@[expose] public section


/-!
# Actual weak PDE for compactly supported Newtonian sources

The a.e. norm bound is derived from the genuine compact support assumption.
The final off-source statement is explicitly distributional; no smooth
harmonic representative or Sobolev/Dirichlet-energy identity is assumed.
-/

noncomputable section

open MeasureTheory Metric Filter Set
open scoped ENNReal Laplacian

namespace HarmonicMeasure.Potential

theorem exists_ae_norm_bound_of_compact_source (d : ℕ)
    (μ : Measure (Euclidean d)) (K : Set (Euclidean d))
    (hK : IsCompact K) (hμ : μ Kᶜ = 0) :
    ∃ M : ℝ, 0 < M ∧ ∀ᵐ y ∂μ, ‖y‖ ≤ M := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (f := fun x : Euclidean d => ‖x‖) continuous_norm.continuousOn
  let M : ℝ := |B| + 1
  refine ⟨M, by dsimp only [M]; positivity, ?_⟩
  have hmem : ∀ᵐ y ∂μ, y ∈ K := by
    apply ae_iff.mpr
    exact hμ
  filter_upwards [hmem] with y hy
  have hb : ‖y‖ ≤ B := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hB y hy
  dsimp only [M]
  linarith [le_abs_self B]

theorem locallyIntegrable_realNewtonianPotential_of_compact_source
    (d : ℕ) (hd : 3 ≤ d) (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    (K : Set (Euclidean d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0) :
    LocallyIntegrable (realNewtonianPotential d μ) := by
  obtain ⟨M, hM, hb⟩ := exists_ae_norm_bound_of_compact_source d μ K hK hμ
  exact locallyIntegrable_realNewtonianPotential d hd μ hM hb

theorem ae_realNewtonianPotential_eq_toReal_of_compact_source
    (d : ℕ) (hd : 3 ≤ d) (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    (K : Set (Euclidean d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0) :
    realNewtonianPotential d μ =ᵐ[volume] fun x => (newtonianPotential d μ x).toReal := by
  obtain ⟨M, hM, hb⟩ := exists_ae_norm_bound_of_compact_source d μ K hK hμ
  exact ae_realNewtonianPotential_eq_toReal d hd μ hM hb

theorem locallyIntegrable_newtonianPotential_toReal_of_compact_source
    (d : ℕ) (hd : 3 ≤ d) (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    (K : Set (Euclidean d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0) :
    LocallyIntegrable (fun x => (newtonianPotential d μ x).toReal) := by
  apply locallyIntegrable_iff.mpr
  intro S hS
  have hi := (locallyIntegrable_realNewtonianPotential_of_compact_source
    d hd μ K hK hμ).integrableOn_isCompact hS
  exact hi.congr (ae_restrict_of_ae
    (ae_realNewtonianPotential_eq_toReal_of_compact_source d hd μ K hK hμ))

theorem ae_newtonianPotential_ne_top_of_compact_source
    (d : ℕ) (hd : 3 ≤ d) (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    (K : Set (Euclidean d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0) :
    ∀ᵐ x ∂volume, newtonianPotential d μ x ≠ ∞ := by
  obtain ⟨M, hM, hb⟩ := exists_ae_norm_bound_of_compact_source d μ K hK hμ
  filter_upwards [ae_ofReal_realNewtonianPotential_eq d hd μ hM hb] with x hx
  rw [← hx]
  exact ENNReal.ofReal_ne_top

/-- The actual extended-potential weak PDE for every finite source supported
on a compact set; the required product integrability was derived earlier. -/
theorem newtonianPotential_weak_equation_of_compact_source
    (d : ℕ) (hd : 3 ≤ d) (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    (K : Set (Euclidean d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    {g : Euclidean d → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hc : HasCompactSupport g) :
    Integrable (fun x => (newtonianPotential d μ x).toReal * (-Δ g x)) ∧
      (∫ x, (newtonianPotential d μ x).toReal * (-Δ g x)) = ∫ y, g y ∂μ := by
  obtain ⟨M, hM, hb⟩ := exists_ae_norm_bound_of_compact_source d μ K hK hμ
  exact newtonianPotential_toReal_weak_equation d hd μ hM hb hg hc

/-- Literal distributional harmonicity off the compact source. This does not
silently assume a smooth harmonic representative or an H1 conclusion. -/
theorem newtonianPotential_weakly_harmonic_off_compact_source
    (d : ℕ) (hd : 3 ≤ d) (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    (K : Set (Euclidean d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    {g : Euclidean d → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hc : HasCompactSupport g) (hs : tsupport g ⊆ Kᶜ) :
    Integrable (fun x => (newtonianPotential d μ x).toReal * (-Δ g x)) ∧
      (∫ x, (newtonianPotential d μ x).toReal * (-Δ g x)) = 0 := by
  have hw := newtonianPotential_weak_equation_of_compact_source d hd μ K hK hμ hg hc
  have hmem : ∀ᵐ y ∂μ, y ∈ K := by
    apply ae_iff.mpr
    exact hμ
  have hz : g =ᵐ[μ] 0 := by
    filter_upwards [hmem] with y hy
    apply image_eq_zero_of_notMem_tsupport
    intro hys
    exact (hs hys) hy
  refine ⟨hw.1, hw.2.trans ?_⟩
  rw [integral_congr_ae hz]
  simp only [Pi.zero_apply, integral_zero]

end HarmonicMeasure.Potential

