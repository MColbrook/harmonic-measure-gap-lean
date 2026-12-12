module

public import WeakGradientLaplacian
public import NewtonianCompactPotential

@[expose] public section


/-!
# The constructed Dirichlet function and its actual Newtonian source equation

The weak-gradient and actual flux identities are converted to Mathlib's
literal Laplacian.  Comparing with the already proved normalized Newtonian
source equation yields a genuinely locally integrable distribution-harmonic
difference. No Newtonian representation, H1 regularity of that potential,
energy identity, or Frostman bound is assumed here.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal Laplacian ContDiff

namespace HarmonicMeasure.Potential
open BMCompactPDE

theorem variationalSource_weak_equation {d : ℕ} {u : FluxSpace d → ℝ}
    {g : FluxSpace d → FluxSpace d} {μ : Measure (FluxSpace d)}
    (hloc : ∀ D : Set (FluxSpace d), Bornology.IsBounded D → SobolevPair 2 D u g)
    (hflux : ∀ φ : FluxSpace d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, φ x ∂μ) = ∫ x, inner ℝ (g x) (gradient φ x))
    {φ : FluxSpace d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ) :
    Integrable (fun x => u x * (-Δ φ x)) ∧
      (∫ x, u x * (-Δ φ x)) = ∫ x, φ x ∂μ := by
  have h := integral_neg_laplacian_eq_weakGradient_pairing
    (hasWeakGradientOn_univ_of_all_bounded hloc) hφ hcφ
  exact ⟨h.1, h.2.2.trans (hflux φ hφ hcφ).symm⟩

/-- Two actual source equations with the same normalized source give a genuine
L1loc distribution-harmonic difference. Atomic pointwise representatives are
not identified; the extended potential's Lebesgue representative is used. -/
theorem variational_minus_newtonian_distributionally_harmonic
    (d : ℕ) (hd : 3 ≤ d) (μ : Measure (FluxSpace d)) [IsFiniteMeasure μ]
    (K : Set (FluxSpace d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    (u : FluxSpace d → ℝ) (hu : LocallyIntegrable u)
    (hsource : ∀ φ : FluxSpace d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Integrable (fun x => u x * (-Δ φ x)) ∧
        (∫ x, u x * (-Δ φ x)) = ∫ x, φ x ∂μ) :
    LocallyIntegrable (fun x => u x - (newtonianPotential d μ x).toReal) ∧
      ∀ φ : FluxSpace d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        Integrable (fun x => (u x - (newtonianPotential d μ x).toReal) * (-Δ φ x)) ∧
        (∫ x, (u x - (newtonianPotential d μ x).toReal) * (-Δ φ x)) = 0 := by
  refine ⟨hu.sub (locallyIntegrable_newtonianPotential_toReal_of_compact_source
    d hd μ K hK hμ), ?_⟩
  intro φ hφ hcφ
  have hleft := hsource φ hφ hcφ
  have hright := newtonianPotential_weak_equation_of_compact_source d hd μ K hK hμ hφ hcφ
  have he : (fun x => (u x - (newtonianPotential d μ x).toReal) * (-Δ φ x)) =
      (fun x => u x * (-Δ φ x) - (newtonianPotential d μ x).toReal * (-Δ φ x)) := by
    funext x
    ring
  rw [he]
  refine ⟨hleft.1.sub hright.1, ?_⟩
  rw [integral_sub hleft.1 hright.1, hleft.2, hright.2, sub_self]

/-- The actual global capacity construction supplies every input above. All
original finite-energy, support, mass, weak-gradient and approximation
properties are retained alongside the new literal PDE and harmonic difference. -/
theorem exists_dirichletFluxSource_with_newtonian_difference (d : ℕ) (hd : 3 ≤ d)
    {K : Set (FluxSpace d)} (hK : IsCompact K) :
    ∃ (u : FluxSpace d → ℝ) (g : FluxSpace d → FluxSpace d) (μ : Measure (FluxSpace d)),
      MemLp u (ENNReal.ofReal (dirichletSobolevExponent d)) volume ∧
      MemLp g 2 volume ∧ Integrable (fun x => ‖g x‖ ^ (2 : ℝ)) volume ∧
      (∀ D : Set (FluxSpace d), Bornology.IsBounded D → SobolevPair 2 D u g) ∧
      IsFiniteMeasure μ ∧ μ.Regular ∧ μ Kᶜ = 0 ∧
      μ univ = ENNReal.ofReal (∫ x, ‖g x‖ ^ (2 : ℝ)) ∧
      μ univ = BMCompactCapacityV2.variationalCapacity 2 K ∧
      (∀ φ : FluxSpace d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∫ x, φ x ∂μ) = ∫ x, inner ℝ (g x) (gradient φ x)) ∧
      (∀ φ : FluxSpace d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        Integrable (fun x => u x * (-Δ φ x)) ∧
          (∫ x, u x * (-Δ φ x)) = ∫ x, φ x ∂μ) ∧
      LocallyIntegrable (fun x => u x - (newtonianPotential d μ x).toReal) ∧
      (∀ φ : FluxSpace d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        Integrable (fun x => (u x - (newtonianPotential d μ x).toReal) * (-Δ φ x)) ∧
        (∫ x, (u x - (newtonianPotential d μ x).toReal) * (-Δ φ x)) = 0) ∧
      ∃ φ : ℕ → FluxSpace d → ℝ, (∀ j, SmoothTest univ (φ j)) ∧
        Filter.Tendsto (fun j => eLpNorm (φ j - u)
          (ENNReal.ofReal (dirichletSobolevExponent d)) volume) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun j => eLpNorm (fun x => gradient (φ j) x - g x) 2 volume)
          Filter.atTop (nhds 0) := by
  obtain ⟨u, g, μ, hu, hg, hE, hloc, hμfinite, hμregular, hμsupport,
    hμenergy, hμmass, hflux, happrox⟩ := exists_dirichletFluxSource d hd hK
  let : IsFiniteMeasure μ := hμfinite
  have hq : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (dirichletSobolevExponent d) :=
    ENNReal.one_le_ofReal.mpr ((by norm_num : (1 : ℝ) ≤ 2).trans
      (two_le_dirichletSobolevExponent d hd))
  have husource := fun φ hφ hcφ => variationalSource_weak_equation hloc hflux
    (φ := φ) hφ hcφ
  have hdiff := variational_minus_newtonian_distributionally_harmonic d hd μ K hK
    hμsupport u (hu.locallyIntegrable hq) husource
  exact ⟨u, g, μ, hu, hg, hE, hloc, hμfinite, hμregular, hμsupport, hμenergy,
    hμmass, hflux, husource, hdiff.1, hdiff.2, happrox⟩

end HarmonicMeasure.Potential

