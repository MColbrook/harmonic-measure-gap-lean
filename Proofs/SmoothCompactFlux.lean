module

public import EquilibriumFluxMass
public import FluxRieszMeasure

@[expose] public section


/-!
# The actual smooth variational flux as a bounded `C₀` functional

The underlying homogeneous Sobolev graph, its minimizing element, first
variation, and obstacle positivity are reused from Murat Akman's MIT-licensed
`bm-compact` formalization, pin `e2a5ea98194ce82d5828af6a5d0651c001d30e9b`,
ported and independently replayed on the pinned Lean 4.35.0 / Mathlib graph.
The submodule and its functional here use the actual classical gradient and
the actual Lebesgue integral; no measure or Newtonian representation is assumed.
-/

noncomputable section
set_option autoImplicit false
open Set CompactlySupported MeasureTheory InnerProductSpace
open scoped ZeroAtInfty ENNReal ContDiff

namespace HarmonicMeasure.Potential

abbrev FluxSpace (d : ℕ) := BMCompactPDE.Space d

/-- Precisely the smooth compactly supported members of `C₀(ℝᵈ)`. -/
def smoothCompactSubmodule (d : ℕ) : Submodule ℝ C₀(FluxSpace d, ℝ) where
  carrier f := ContDiff ℝ ∞ (f : FluxSpace d → ℝ) ∧ HasCompactSupport (f : FluxSpace d → ℝ)
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' c f hf := by
    refine ⟨hf.1.const_smul c, ?_⟩
    exact hf.2.isCompact.of_isClosed_subset (isClosed_tsupport (c • (f : FluxSpace d → ℝ)))
      (tsupport_smul_subset_right (fun _ : FluxSpace d => c) f)

/-- Bundle an actual smooth compact test as a member of that submodule. -/
def smoothCompactOfTest {d : ℕ} (f : FluxSpace d → ℝ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : smoothCompactSubmodule d :=
  ⟨(⟨⟨f, hf.continuous⟩, hc⟩ : C_c(FluxSpace d, ℝ)), ⟨hf, hc⟩⟩

@[simp] theorem smoothCompactOfTest_apply {d : ℕ} (f : FluxSpace d → ℝ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (x : FluxSpace d) :
    (smoothCompactOfTest f hf hc : C₀(FluxSpace d, ℝ)) x = f x := rfl

theorem smoothCompact_isTest {d : ℕ} (f : smoothCompactSubmodule d) :
    BMCompactPDE.SmoothTest univ (f : C₀(FluxSpace d, ℝ)) :=
  ⟨f.2.1, f.2.2, subset_univ _⟩

/-- An actual nonnegative smooth unit cutoff for any compact obstacle. -/
theorem exists_smoothCompact_unit_cutoff {d : ℕ} {K : Set (FluxSpace d)} (hK : IsCompact K) :
    ∃ η : smoothCompactSubmodule d,
      (∀ x, 0 ≤ (η : C₀(FluxSpace d, ℝ)) x ∧ (η : C₀(FluxSpace d, ℝ)) x ≤ 1) ∧
      (∀ x ∈ K, (η : C₀(FluxSpace d, ℝ)) x = 1) := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (f := fun x : FluxSpace d => ‖x‖) continuous_norm.continuousOn
  let b : ContDiffBump (0 : FluxSpace d) :=
    { rIn := |B| + 1, rOut := |B| + 2,
      rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  refine ⟨smoothCompactOfTest b b.contDiff b.hasCompactSupport, ?_, ?_⟩
  · intro x
    exact ⟨b.nonneg, b.le_one⟩
  · intro x hx
    apply b.one_of_mem_closedBall
    change dist x 0 ≤ |B| + 1
    rw [dist_zero_right]
    have hb : ‖x‖ ≤ B := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hB x hx
    linarith [le_abs_self B]

open BMCompactPDE

variable (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]

theorem integrable_smoothCompact_flux {d : ℕ} (hp : 1 < p)
    (w : exteriorHomogeneousGraph p q d) (f : smoothCompactSubmodule d) :
    Integrable (fun x => inner ℝ (pFlux p (w.1.2 x))
      (gradient (f : C₀(FluxSpace d, ℝ)) x)) := by
  let := holderConjugate_p_dual hp
  exact inner_integrable_of_memLp (memLp_pFlux hp (Lp.memLp w.1.2))
    (BMCompactCapacityV2.gradient_smooth_compactSupport_memLp
      (ENNReal.ofReal p) f.2.1 f.2.2)

/-- The literal classical-gradient/Lebesgue pairing of the minimizing field. -/
def smoothCompactFlux {d : ℕ} (hp : 1 < p)
    (w : exteriorHomogeneousGraph p q d) : smoothCompactSubmodule d →ₗ[ℝ] ℝ where
  toFun f := ∫ x, inner ℝ (pFlux p (w.1.2 x)) (gradient (f : C₀(FluxSpace d, ℝ)) x)
  map_add' f g := by
    have he : (fun x => inner ℝ (pFlux p (w.1.2 x))
        (gradient ((f + g : smoothCompactSubmodule d) : C₀(FluxSpace d, ℝ)) x)) =
        (fun x => inner ℝ (pFlux p (w.1.2 x)) (gradient (f : C₀(FluxSpace d, ℝ)) x) +
          inner ℝ (pFlux p (w.1.2 x)) (gradient (g : C₀(FluxSpace d, ℝ)) x)) := by
      funext x
      change inner ℝ _ (gradient (((f : C₀(FluxSpace d, ℝ)) : FluxSpace d → ℝ) + ((g : C₀(FluxSpace d, ℝ)) : FluxSpace d → ℝ)) x) = _
      rw [gradient_add_smooth_actual f.2.1 g.2.1]
      exact inner_add_right _ _ _
    rw [he]
    exact integral_add (integrable_smoothCompact_flux p q hp w f)
      (integrable_smoothCompact_flux p q hp w g)
  map_smul' c f := by
    have he : (fun x => inner ℝ (pFlux p (w.1.2 x))
        (gradient ((c • f : smoothCompactSubmodule d) : C₀(FluxSpace d, ℝ)) x)) =
        (fun x => c * inner ℝ (pFlux p (w.1.2 x))
          (gradient (f : C₀(FluxSpace d, ℝ)) x)) := by
      funext x
      change inner ℝ _ (gradient (c • ((f : C₀(FluxSpace d, ℝ)) : FluxSpace d → ℝ)) x) = _
      rw [gradient_smul_smooth_actual f.2.1 c]
      exact real_inner_smul_right _ _ _
    rw [he, integral_const_mul]
    rfl

/-- For a genuine variational minimum, obstacle positivity yields a positive
bounded extension of the actual flux, with bound its full minimizing energy. -/
theorem exists_positive_extension_of_capacity_minimum {d : ℕ} (hp : 1 < p)
    {K : Set (FluxSpace d)} (hK : IsCompact K)
    {w : exteriorHomogeneousGraph p q d} (hw : w ∈ exteriorCapacityClass p q K)
    (hm : ∀ z ∈ exteriorCapacityClass p q K, ‖w.1.2‖ ^ p ≤ ‖z.1.2‖ ^ p) :
    ∃ G : C₀(FluxSpace d, ℝ) →L[ℝ] ℝ,
      (∀ f : smoothCompactSubmodule d, G f = smoothCompactFlux p q hp w f) ∧
      ‖G‖ ≤ ∫ x, ‖w.1.2 x‖ ^ p ∧
      (∀ f : C₀(FluxSpace d, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ G f) := by
  obtain ⟨η, hη, hone⟩ := exists_smoothCompact_unit_cutoff hK
  have hmass := (exteriorCapacity_minimum_flux_mass p q hp hw hm
    (smoothCompact_isTest η) hone).1
  have hpos : ∀ f : smoothCompactSubmodule d,
      (∀ x ∈ K, 0 ≤ (f : C₀(FluxSpace d, ℝ)) x) → 0 ≤ smoothCompactFlux p q hp w f := by
    intro f hf
    exact exteriorCapacity_minimum_flux_nonneg p q hp hw hm (smoothCompact_isTest f) hf
  obtain ⟨G, hagree, hnorm, hGpos⟩ := exists_positive_c0_extension
    (smoothCompactSubmodule d) K (smoothCompactFlux p q hp w) η hη hone hpos
  exact ⟨G, hagree, hnorm.trans_eq hmass, hGpos⟩

end HarmonicMeasure.Potential

