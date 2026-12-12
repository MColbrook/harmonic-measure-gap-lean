module

public import DistributionLiouville
public import NewtonianAverageDecay
public import HilbertDistributionTransport
public import WeakSobolevAE

@[expose] public section


/-!
# Actual Newtonian representation of the variational source

The difference of the two literal source equations is distribution harmonic.
Its normalized first moments vanish by global Lp integrability of the
variational function and the independently proved Newtonian mass-growth
bound. The genuine L1 Liouville theorem therefore identifies the actual
functions almost everywhere. In particular the extended potential's
Lebesgue representative inherits the constructed L2 weak gradient.

The resulting weak gradient is used in the subsequent energy estimates.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Laplacian ENNReal

namespace HarmonicMeasure.Potential

theorem native_average_norm_sub_le {d : ℕ} {u v : PDE.Vec d → ℝ}
    (hu : LocallyIntegrable u) (hv : LocallyIntegrable v)
    (a : PDE.Vec d) {R : ℝ} (hR : 0 < R) :
    PDE.integralAverage (PDE.euclideanBall a R) (fun x => ‖u x - v x‖) ≤
      PDE.integralAverage (PDE.euclideanBall a R) (fun x => ‖u x‖) +
        PDE.integralAverage (PDE.euclideanBall a R) (fun x => ‖v x‖) := by
  have hui : IntegrableOn u (PDE.euclideanBall a R) :=
    (hu.integrableOn_isCompact (PDE.isCompact_euclideanClosedBall a hR.le)).mono_set
      (PDE.euclideanBall_subset_euclideanClosedBall a R)
  have hvi : IntegrableOn v (PDE.euclideanBall a R) :=
    (hv.integrableOn_isCompact (PDE.isCompact_euclideanClosedBall a hR.le)).mono_set
      (PDE.euclideanBall_subset_euclideanClosedBall a R)
  have hi : (∫ x in PDE.euclideanBall a R, ‖u x - v x‖) ≤
      (∫ x in PDE.euclideanBall a R, ‖u x‖) + ∫ x in PDE.euclideanBall a R, ‖v x‖ := by
    rw [← integral_add hui.norm hvi.norm]
    exact integral_mono (hui.sub hvi).norm (hui.norm.add hvi.norm) (fun x => norm_sub_le _ _)
  unfold PDE.integralAverage
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr ENNReal.toReal_nonneg)

/-- Uniqueness and actual representation follow from the literal source
equation, finite compact source, and actual global Lp membership. -/
theorem ae_eq_newtonianPotential_of_compact_source
    (d : ℕ) (hd : 3 ≤ d) (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    (K : Set (Euclidean d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    {u : Euclidean d → ℝ} {p : ℝ} (hp : 1 < p)
    (hu : MemLp u (ENNReal.ofReal p) volume)
    (hsource : ∀ φ : Euclidean d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      Integrable (fun x => u x * (-Δ φ x)) ∧
        (∫ x, u x * (-Δ φ x)) = ∫ x, φ x ∂μ) :
    u =ᵐ[volume] (fun x => (newtonianPotential d μ x).toReal) := by
  have huloc : LocallyIntegrable u := hu.locallyIntegrable (ENNReal.one_le_ofReal.mpr hp.le)
  have hUloc := locallyIntegrable_newtonianPotential_toReal_of_compact_source d hd μ K hK hμ
  have hdiff := variational_minus_newtonian_distributionally_harmonic d hd μ K hK hμ u huloc hsource
  let w : PDE.Vec d → ℝ := fun x =>
    u (PDE.Internal.toHilbert x) - (newtonianPotential d μ (PDE.Internal.toHilbert x)).toReal
  have hw : LocallyIntegrable w := locallyIntegrable_comp_toHilbert hdiff.1
  have hweak : ∀ φ : PDE.Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ x, w x * PDE.euclideanCoordLaplacian φ x) = 0 :=
    native_distributional_harmonic_of_hilbert (fun φ hφ hcφ => (hdiff.2 φ hφ hcφ).2)
  have hlu := native_average_norm_double_nat_tendsto_zero_of_memLp d (by omega) hp
    (hu.comp_measurePreserving PDE.Internal.measurePreserving_toHilbert) 0
  have hlU := native_average_newtonianPotential_double_nat_tendsto_zero d hd μ K hK hμ
  have hlim : Tendsto (fun n : ℕ =>
      PDE.integralAverage (PDE.euclideanBall 0 (2 * ((n : ℝ) + 1))) (fun x => ‖w x‖))
      atTop (𝓝 0) := by
    apply squeeze_zero (fun n => ?_) (fun n => ?_)
      (by simpa only [add_zero] using hlu.add hlU)
    · exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
        (integral_nonneg (fun _ => norm_nonneg _))
    · exact native_average_norm_sub_le (locallyIntegrable_comp_toHilbert huloc)
        (locallyIntegrable_comp_toHilbert hUloc) 0 (by positivity)
  have hz : w =ᵐ[volume] 0 :=
    ae_eq_zero_of_distributional_of_average_norm_tendsto (by omega) hw hweak hlim
  have hpull := PDE.Internal.measurePreserving_toHilbert_symm.quasiMeasurePreserving.ae hz
  filter_upwards [hpull] with x hx
  have hx' : u x - (newtonianPotential d μ x).toReal = 0 := by
    simpa only [w, ContinuousLinearEquiv.apply_symm_apply, Pi.zero_apply] using hx
  exact sub_eq_zero.mp hx'

/-- The actual constructed source has the genuine Newtonian representation
and an L2 weak gradient. Every original minimum-source property is retained. -/
theorem exists_dirichletFluxSource_with_newtonian_representation (d : ℕ) (hd : 3 ≤ d)
    {K : Set (FluxSpace d)} (hK : IsCompact K) :
    ∃ (u : FluxSpace d → ℝ) (g : FluxSpace d → FluxSpace d) (μ : Measure (FluxSpace d)),
      MemLp u (ENNReal.ofReal (dirichletSobolevExponent d)) volume ∧
      MemLp g 2 volume ∧ Integrable (fun x => ‖g x‖ ^ (2 : ℝ)) volume ∧
      (∀ D : Set (FluxSpace d), Bornology.IsBounded D → BMCompactPDE.SobolevPair 2 D u g) ∧
      IsFiniteMeasure μ ∧ μ.Regular ∧ μ Kᶜ = 0 ∧
      μ univ = ENNReal.ofReal (∫ x, ‖g x‖ ^ (2 : ℝ)) ∧
      μ univ = BMCompactCapacityV2.variationalCapacity 2 K ∧
      (∀ φ : FluxSpace d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        (∫ x, φ x ∂μ) = ∫ x, inner ℝ (g x) (gradient φ x)) ∧
      u =ᵐ[volume] (fun x => (newtonianPotential d μ x).toReal) ∧
      MemLp (fun x => (newtonianPotential d μ x).toReal)
        (ENNReal.ofReal (dirichletSobolevExponent d)) volume ∧
      (∀ D : Set (FluxSpace d), Bornology.IsBounded D → BMCompactPDE.SobolevPair 2 D
        (fun x => (newtonianPotential d μ x).toReal) g) ∧
      BMCompactPDE.HasWeakGradientOn univ (fun x => (newtonianPotential d μ x).toReal) g ∧
      ∃ φ : ℕ → FluxSpace d → ℝ, (∀ j, BMCompactPDE.SmoothTest univ (φ j)) ∧
        Tendsto (fun j => eLpNorm (φ j - u)
          (ENNReal.ofReal (dirichletSobolevExponent d)) volume) atTop (𝓝 0) ∧
        Tendsto (fun j => eLpNorm (fun x => gradient (φ j) x - g x) 2 volume)
          atTop (𝓝 0) := by
  obtain ⟨u, g, μ, hu, hg, hE, hloc, hμfinite, hμregular, hμsupport,
    hμenergy, hμmass, hflux, happrox⟩ := exists_dirichletFluxSource d hd hK
  let : IsFiniteMeasure μ := hμfinite
  have hp : 1 < dirichletSobolevExponent d :=
    lt_of_lt_of_le (by norm_num) (two_le_dirichletSobolevExponent d hd)
  have hrep := ae_eq_newtonianPotential_of_compact_source d hd μ K hK hμsupport hp hu
    (fun φ hφ hcφ => variationalSource_weak_equation hloc hflux hφ hcφ)
  have hUlp := MemLp.ae_eq hrep hu
  have hUloc (D : Set (FluxSpace d)) (hD : Bornology.IsBounded D) :
      BMCompactPDE.SobolevPair 2 D (fun x => (newtonianPotential d μ x).toReal) g :=
    (hloc D hD).congr (ae_restrict_of_ae hrep) (Eventually.of_forall (fun _ => rfl))
  exact ⟨u, g, μ, hu, hg, hE, hloc, hμfinite, hμregular, hμsupport, hμenergy,
    hμmass, hflux, hrep, hUlp, hUloc, hasWeakGradientOn_univ_of_all_bounded hUloc, happrox⟩

end HarmonicMeasure.Potential

