module

public import EquilibriumFluxMeasure

@[expose] public section


/-!
# A constructed global finite-Dirichlet-energy source in dimensions at least three

This specializes the genuine subcritical homogeneous variational construction
to `p = 2`.  It provides an actual `L^(2d/(d-2))` function, an actual global
`L²` weak gradient, and a finite regular measure representing its distributional
negative divergence.  The scalar/gradient smooth approximation is retained.

The measure has mass equal to the *variational* capacity defined through
smooth obstacle competitors.  Equality with the normalized Newtonian-energy
capacity, and identification of the function with the Newtonian potential,
are not asserted here.  Reuse and licenses are recorded in the imported modules.
-/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter InnerProductSpace
open scoped ENNReal Topology ContDiff

namespace HarmonicMeasure.Potential
open BMCompactPDE

/-- The critical Sobolev exponent of the global homogeneous Dirichlet space. -/
def dirichletSobolevExponent (d : ℕ) : ℝ := (d : ℝ) * 2 / ((d : ℝ) - 2)

theorem two_le_dirichletSobolevExponent (d : ℕ) (hd : 3 ≤ d) :
    2 ≤ dirichletSobolevExponent d := by
  have hdr : (3 : ℝ) ≤ d := by exact_mod_cast hd
  unfold dirichletSobolevExponent
  apply (le_div_iff₀ (by linarith : 0 < (d : ℝ) - 2)).mpr
  nlinarith

/-- No source measure, Sobolev minimizer, weak-gradient relation, or flux
equation is assumed: all are constructed from a compact set. -/
theorem exists_dirichletFluxSource (d : ℕ) (hd : 3 ≤ d)
    {K : Set (FluxSpace d)} (hK : IsCompact K) :
    ∃ (u : FluxSpace d → ℝ) (g : FluxSpace d → FluxSpace d) (μ : Measure (FluxSpace d)),
      MemLp u (ENNReal.ofReal (dirichletSobolevExponent d)) volume ∧
      MemLp g 2 volume ∧
      Integrable (fun x => ‖g x‖ ^ (2 : ℝ)) volume ∧
      (∀ D : Set (FluxSpace d), Bornology.IsBounded D → SobolevPair 2 D u g) ∧
      IsFiniteMeasure μ ∧ μ.Regular ∧ μ Kᶜ = 0 ∧
      μ univ = ENNReal.ofReal (∫ x, ‖g x‖ ^ (2 : ℝ)) ∧
      μ univ = BMCompactCapacityV2.variationalCapacity 2 K ∧
      (∀ φ : FluxSpace d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∫ x, φ x ∂μ) = ∫ x, inner ℝ (g x) (gradient φ x)) ∧
      ∃ φ : ℕ → FluxSpace d → ℝ, (∀ j, SmoothTest univ (φ j)) ∧
        Tendsto (fun j => eLpNorm (φ j - u)
          (ENNReal.ofReal (dirichletSobolevExponent d)) volume) atTop (𝓝 0) ∧
        Tendsto (fun j => eLpNorm (fun x => gradient (φ j) x - g x) 2 volume)
          atTop (𝓝 0) := by
  let q : ℝ := dirichletSobolevExponent d
  have hq : 2 ≤ q := two_le_dirichletSobolevExponent d hd
  let : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩
  let : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  have hpd : (2 : ℝ) < d := by exact_mod_cast (by omega : 2 < d)
  obtain ⟨w, hw, _hm, μ, hμfinite, hμregular, hμsupport, hμenergy, hμmass, hμtest⟩ :=
    exists_subcritical_equilibriumFluxMeasure 2 q (by norm_num) hpd rfl hK
  obtain ⟨φ, hφ, hφu, hφg⟩ := exteriorHomogeneousGraph_smooth_approximation 2 q w
  refine ⟨w.1.1, w.1.2, μ, Lp.memLp w.1.1, ?_,
    integrable_norm_rpow_of_memLp (by norm_num : 1 < (2 : ℝ)) (Lp.memLp w.1.2), ?_, hμfinite, hμregular,
    hμsupport, hμenergy, hμmass, ?_, φ, hφ, hφu, ?_⟩
  · simpa only [ENNReal.ofReal_ofNat] using Lp.memLp w.1.2
  · intro D hD
    exact exteriorHomogeneousGraph_sobolev_on_bounded 2 q (by norm_num) hq w hD
  · intro ψ hψ hcψ
    simpa only [pFlux_two] using hμtest ψ hψ hcψ
  · simpa only [ENNReal.ofReal_ofNat] using hφg

end HarmonicMeasure.Potential

