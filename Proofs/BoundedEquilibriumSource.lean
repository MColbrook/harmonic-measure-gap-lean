module

public import PotentialUpperBound
public import ObstacleMinimumBounds
public import DirichletRepresentation

@[expose] public section

set_option backward.privateInPublic true


/-!
# A constructed bounded Newtonian source from the actual obstacle minimum

The source is the finite Radon flux measure of the actual homogeneous
minimum. Its Newtonian representation has already been proved from the
literal source equation. Genuine obstacle-preserving clipping and lower
semicontinuity now give an everywhere bound on the actual ENNReal potential,
and hence finite actual Newtonian energy bounded by the source mass.

Equality of this energy with the mass, equality of the two capacity models,
the quasi-everywhere lower obstacle bound, and Brownian identification are
further obligations; none is included as a field of the source.
-/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff

namespace HarmonicMeasure.Potential
open BMCompactPDE

private instance instDirichletExponentFact : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem dirichletCapacity_minimum_potential_le_one (d : ℕ) (hd : 3 ≤ d)
    (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)]
    (hq : q = (d : ℝ) * 2 / ((d : ℝ) - 2))
    {K : Set (FluxSpace d)} (hK : IsCompact K)
    {w : exteriorHomogeneousGraph 2 q d} (hw : w ∈ exteriorCapacityClass 2 q K)
    (hm : ∀ z ∈ exteriorCapacityClass 2 q K, ‖w.1.2‖ ^ (2 : ℝ) ≤ ‖z.1.2‖ ^ (2 : ℝ))
    (μ : Measure (FluxSpace d)) [IsFiniteMeasure μ] (hμ : μ Kᶜ = 0)
    (hflux : ∀ φ : FluxSpace d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ x, φ x ∂μ) = ∫ x, inner ℝ (w.1.2 x) (gradient φ x)) :
    ((w.1.1 : FluxSpace d → ℝ) =ᵐ[volume] fun x => (newtonianPotential d μ x).toReal) ∧
      (∀ x, newtonianPotential d μ x ≤ 1) ∧ newtonianEnergy d μ ≤ μ univ := by
  have htwo : 2 ≤ q := by
    rw [hq]
    exact two_le_dirichletSobolevExponent d hd
  have hloc (D : Set (FluxSpace d)) (hD : Bornology.IsBounded D) :
      SobolevPair 2 D (w.1.1 : FluxSpace d → ℝ) (w.1.2 : FluxSpace d → FluxSpace d) :=
    exteriorHomogeneousGraph_sobolev_on_bounded 2 q (by norm_num) htwo w hD
  have hrep := ae_eq_newtonianPotential_of_compact_source d hd μ K hK hμ
    (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) htwo) (Lp.memLp w.1.1)
    (fun φ hφ hcφ => variationalSource_weak_equation hloc hflux hφ hcφ)
  have hminbound := dirichletCapacity_minimum_ae_bounds q hd hq hw hm
  have hboundAE : ∀ᵐ x ∂volume, (newtonianPotential d μ x).toReal ≤ 1 := by
    filter_upwards [hrep, hminbound] with x hx hb
    rw [← hx]
    exact hb.2
  have hbound := newtonianPotential_le_one_of_ae_toReal_le d hd μ K hK hμ hboundAE
  exact ⟨hrep, hbound, newtonianEnergy_le_mass_of_potential_le_one d μ hbound⟩

/-- All inputs are constructed from the compact obstacle. The potential is
literal and extended-valued; the pointwise bound itself proves its finiteness. -/
theorem exists_bounded_dirichlet_equilibrium_source (d : ℕ) (hd : 3 ≤ d)
    {K : Set (FluxSpace d)} (hK : IsCompact K) :
    ∃ (g : FluxSpace d → FluxSpace d) (μ : Measure (FluxSpace d)),
      IsFiniteMeasure μ ∧ μ.Regular ∧ μ Kᶜ = 0 ∧
      μ univ = ENNReal.ofReal (∫ x, ‖g x‖ ^ (2 : ℝ)) ∧
      μ univ = BMCompactCapacityV2.variationalCapacity 2 K ∧
      (∀ x, newtonianPotential d μ x ≤ 1) ∧
      newtonianEnergy d μ ≤ μ univ ∧ newtonianEnergy d μ ≠ ⊤ ∧
      MemLp (fun x => (newtonianPotential d μ x).toReal)
        (ENNReal.ofReal (dirichletSobolevExponent d)) volume ∧
      MemLp g 2 volume ∧ Integrable (fun x => ‖g x‖ ^ (2 : ℝ)) volume ∧
      (∀ D : Set (FluxSpace d), Bornology.IsBounded D →
        SobolevPair 2 D (fun x => (newtonianPotential d μ x).toReal) g) ∧
      HasWeakGradientOn univ (fun x => (newtonianPotential d μ x).toReal) g ∧
      (∀ φ : FluxSpace d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        (∫ x, φ x ∂μ) = ∫ x, inner ℝ (g x) (gradient φ x)) ∧
      ∃ φ : ℕ → FluxSpace d → ℝ, (∀ j, SmoothTest univ (φ j)) ∧
        Tendsto (fun j => eLpNorm (φ j - fun x => (newtonianPotential d μ x).toReal)
          (ENNReal.ofReal (dirichletSobolevExponent d)) volume) atTop (𝓝 0) ∧
        Tendsto (fun j => eLpNorm (fun x => gradient (φ j) x - g x) 2 volume)
          atTop (𝓝 0) := by
  let q : ℝ := dirichletSobolevExponent d
  have htwo : 2 ≤ q := two_le_dirichletSobolevExponent d hd
  let : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  have hpd : (2 : ℝ) < d := by exact_mod_cast (by omega : 2 < d)
  obtain ⟨w, hw, hm, μ, hμfinite, hμregular, hμsupport, hμenergy, hμmass, hμtest⟩ :=
    exists_subcritical_equilibriumFluxMeasure 2 q (by norm_num) hpd rfl hK
  let : IsFiniteMeasure μ := hμfinite
  have hflux (φ : FluxSpace d → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ) :
      (∫ x, φ x ∂μ) = ∫ x, inner ℝ (w.1.2 x) (gradient φ x) := by
    simpa only [pFlux_two] using hμtest φ hφ hcφ
  obtain ⟨hrep, hbound, henergy⟩ :=
    dirichletCapacity_minimum_potential_le_one d hd q rfl hK hw hm μ hμsupport hflux
  have hUlp := MemLp.ae_eq hrep (Lp.memLp w.1.1)
  have hUloc (D : Set (FluxSpace d)) (hD : Bornology.IsBounded D) :
      SobolevPair 2 D (fun x => (newtonianPotential d μ x).toReal)
        (w.1.2 : FluxSpace d → FluxSpace d) :=
    (exteriorHomogeneousGraph_sobolev_on_bounded 2 q (by norm_num) htwo w hD).congr
      (ae_restrict_of_ae hrep) (Eventually.of_forall (fun _ => rfl))
  have hg : MemLp (w.1.2 : FluxSpace d → FluxSpace d) 2 volume := by
    simpa only [ENNReal.ofReal_ofNat] using Lp.memLp w.1.2
  obtain ⟨φ, hφ, hφu, hφg⟩ := exteriorHomogeneousGraph_smooth_approximation 2 q w
  have he (j : ℕ) : eLpNorm (φ j - (w.1.1 : FluxSpace d → ℝ)) (ENNReal.ofReal q) volume =
      eLpNorm (φ j - fun x => (newtonianPotential d μ x).toReal) (ENNReal.ofReal q) volume :=
    eLpNorm_congr_ae (EventuallyEq.rfl.sub hrep)
  refine ⟨w.1.2, μ, hμfinite, hμregular, hμsupport, hμenergy, hμmass, hbound, henergy,
    ne_of_lt (henergy.trans_lt (measure_lt_top μ univ)), hUlp, hg,
    integrable_norm_rpow_of_memLp (by norm_num : 1 < (2 : ℝ)) (Lp.memLp w.1.2),
    hUloc, hasWeakGradientOn_univ_of_all_bounded hUloc, hflux, φ, hφ, ?_, ?_⟩
  · simpa only [he] using hφu
  · simpa only [ENNReal.ofReal_ofNat] using hφg

end HarmonicMeasure.Potential

