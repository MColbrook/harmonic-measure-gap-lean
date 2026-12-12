module

public import SmoothCompactFlux

@[expose] public section


/-!
# A genuine finite Radon source for the homogeneous capacity minimum

The measure is constructed from the classical-gradient flux of the actual
global homogeneous Sobolev minimizer.  Its support and mass are proved, not
stored as assumed fields.  The minimizer and its first variation reuse the
attributed MIT Akman port described in `SmoothCompactFlux.lean`; representation
uses Mathlib's kernel-checked Hahn--Banach and Riesz--Markov theorems.

This file does not identify this measure with the separately constructed
Newtonian-energy equilibrium measure, assert `u = Φ * μ`, or prove the
Dirichlet/Newtonian energy identity.  Those are distinct further obligations.
-/

noncomputable section
set_option autoImplicit false
open Set CompactlySupported MeasureTheory InnerProductSpace
open scoped ZeroAtInfty ENNReal ContDiff

namespace HarmonicMeasure.Potential
open BMCompactPDE

variable (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]

/-- A smooth test vanishing on the obstacle has zero actual minimizing flux. -/
theorem smoothCompactFlux_eq_zero_on_obstacle {d : ℕ} (hp : 1 < p)
    {K : Set (FluxSpace d)} {w : exteriorHomogeneousGraph p q d}
    (hw : w ∈ exteriorCapacityClass p q K)
    (hm : ∀ z ∈ exteriorCapacityClass p q K, ‖w.1.2‖ ^ p ≤ ‖z.1.2‖ ^ p)
    (f : smoothCompactSubmodule d)
    (hf : ∀ x ∈ K, (f : C₀(FluxSpace d, ℝ)) x = 0) :
    smoothCompactFlux p q hp w f = 0 := by
  have hpos := exteriorCapacity_minimum_flux_nonneg p q hp hw hm
    (smoothCompact_isTest f) (by intro x hx; rw [hf x hx])
  have hneg := exteriorCapacity_minimum_flux_nonneg p q hp hw hm
    (smoothCompact_isTest ((-1 : ℝ) • f)) (by
      intro x hx
      change 0 ≤ (-1 : ℝ) * (f : C₀(FluxSpace d, ℝ)) x
      rw [hf x hx, mul_zero])
  change 0 ≤ smoothCompactFlux p q hp w f at hpos
  change 0 ≤ smoothCompactFlux p q hp w ((-1 : ℝ) • f) at hneg
  rw [map_smul] at hneg
  change 0 ≤ (-1 : ℝ) * smoothCompactFlux p q hp w f at hneg
  linarith

/-- A finite regular measure representing every smooth compact flux test of
the actual minimizer, with support in the obstacle and exact minimizing mass. -/
theorem exists_equilibriumFluxMeasure_of_minimum {d : ℕ} (hp : 1 < p)
    {K : Set (FluxSpace d)} (hK : IsCompact K)
    {w : exteriorHomogeneousGraph p q d} (hw : w ∈ exteriorCapacityClass p q K)
    (hm : ∀ z ∈ exteriorCapacityClass p q K, ‖w.1.2‖ ^ p ≤ ‖z.1.2‖ ^ p) :
    ∃ μ : Measure (FluxSpace d), IsFiniteMeasure μ ∧ μ.Regular ∧ μ Kᶜ = 0 ∧
      μ univ = ENNReal.ofReal (∫ x, ‖w.1.2 x‖ ^ p) ∧
      μ univ = BMCompactCapacityV2.variationalCapacity p K ∧
      ∀ φ : FluxSpace d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∫ x, φ x ∂μ) = ∫ x, inner ℝ (pFlux p (w.1.2 x)) (gradient φ x) := by
  obtain ⟨G, hagree, hnorm, hGpos⟩ :=
    exists_positive_extension_of_capacity_minimum p q hp hK hw hm
  let M : ℝ := ∫ x, ‖w.1.2 x‖ ^ p
  have hM : 0 ≤ M := integral_nonneg (fun x => Real.rpow_nonneg (norm_nonneg _) p)
  let μ : Measure (FluxSpace d) := positiveC0Measure G hGpos
  let : μ.Regular := regular_positiveC0Measure G hGpos
  let : IsFiniteMeasure μ := isFiniteMeasure_positiveC0Measure G hGpos hM hnorm
  have hrepr (φ : FluxSpace d → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
      (∫ x, φ x ∂μ) = ∫ x, inner ℝ (pFlux p (w.1.2 x)) (gradient φ x) := by
    let f : C_c(FluxSpace d, ℝ) := ⟨⟨φ, hφ.continuous⟩, hc⟩
    calc
      (∫ x, φ x ∂μ) = G (compactToC0 f) := integral_positiveC0Measure G hGpos f
      _ = G (smoothCompactOfTest φ hφ hc) := rfl
      _ = smoothCompactFlux p q hp w (smoothCompactOfTest φ hφ hc) := hagree _
      _ = ∫ x, inner ℝ (pFlux p (w.1.2 x)) (gradient φ x) := rfl
  have hcompact_zero (L : Set (FluxSpace d)) (hL : IsCompact L) (hLK : L ⊆ Kᶜ) :
      μ L = 0 := by
    obtain ⟨f, hf⟩ := BMCompactCapacityV2.exists_admissible_of_isCompact
      hL hK.isClosed.isOpen_compl hLK
    have hθ : ContDiff ℝ ∞ (fun x => (f x) ^ 2) := hf.1.pow 2
    have hcθ : HasCompactSupport (fun x => (f x) ^ 2) :=
      hf.2.1.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
    have hzeroK : ∀ x ∈ K, f x = 0 := by
      intro x hx
      apply image_eq_zero_of_notMem_tsupport
      intro hs
      exact (hf.2.2.1 hs) hx
    have hzflux := smoothCompactFlux_eq_zero_on_obstacle p q hp hw hm
      (smoothCompactOfTest (fun x => (f x) ^ 2) hθ hcθ) (by
        intro x hx
        change (f x) ^ 2 = 0
        rw [hzeroK x hx]
        norm_num)
    have hz : (∫ x, (f x) ^ 2 ∂μ) = 0 := by
      rw [hrepr _ hθ hcθ]
      exact hzflux
    have hae : (fun x => (f x) ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (f x))
        (hθ.continuous.integrable_of_hasCompactSupport hcθ)).mp hz
    apply measure_mono_null (t := {x | ¬ (f x) ^ 2 = 0}) ?_ (ae_iff.mp hae)
    intro x hx
    exact pow_ne_zero 2 (by have h := hf.2.2.2 x hx; linarith)
  have hsource : μ Kᶜ = 0 := by
    apply le_antisymm ?_ bot_le
    rw [hK.isClosed.isOpen_compl.measure_eq_iSup_isCompact]
    refine iSup_le fun L => iSup_le fun hLK => iSup_le fun hL => ?_
    exact (hcompact_zero L hL hLK).le
  obtain ⟨η, hη, hone⟩ := exists_smoothCompact_unit_cutoff hK
  let ηc : C_c(FluxSpace d, ℝ) :=
    ⟨(η : C₀(FluxSpace d, ℝ)).toContinuousMap, η.2.2⟩
  have hmass : G (compactToC0 ηc) = M := by
    change G (η : C₀(FluxSpace d, ℝ)) = M
    rw [hagree η]
    exact (exteriorCapacity_minimum_flux_mass p q hp hw hm (smoothCompact_isTest η) hone).1
  have htotal : μ univ = ENNReal.ofReal M :=
    positiveC0Measure_univ_eq G hGpos hM hnorm ηc hη hmass
  have hcap : μ univ = BMCompactCapacityV2.variationalCapacity p K := by
    rw [htotal]
    have h := (exteriorCapacity_minimum_flux_mass p q hp hw hm
      (smoothCompact_isTest η) hone)
    rw [h.1] at h
    exact h.2
  exact ⟨μ, inferInstance, inferInstance, hsource, htotal, hcap, hrepr⟩

/-- In the actual subcritical range no variational minimizer is assumed:
the accepted global homogeneous construction supplies it and this theorem
constructs its finite, supported, exactly normalized Radon flux measure. -/
theorem exists_subcritical_equilibriumFluxMeasure {d : ℕ} (hp : 1 < p)
    (hpd : p < (d : ℝ)) (hq : q = (d : ℝ) * p / ((d : ℝ) - p))
    {K : Set (FluxSpace d)} (hK : IsCompact K) :
    ∃ w ∈ exteriorCapacityClass p q K,
      (∀ z ∈ exteriorCapacityClass p q K, ‖w.1.2‖ ^ p ≤ ‖z.1.2‖ ^ p) ∧
      ∃ μ : Measure (FluxSpace d), IsFiniteMeasure μ ∧ μ.Regular ∧ μ Kᶜ = 0 ∧
        μ univ = ENNReal.ofReal (∫ x, ‖w.1.2 x‖ ^ p) ∧
        μ univ = BMCompactCapacityV2.variationalCapacity p K ∧
        ∀ φ : FluxSpace d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          (∫ x, φ x ∂μ) = ∫ x, inner ℝ (pFlux p (w.1.2 x)) (gradient φ x) := by
  obtain ⟨w, hw, hm⟩ := exists_exteriorCapacityClass_minimum p q hp hpd hq hK
  exact ⟨w, hw, hm, exists_equilibriumFluxMeasure_of_minimum p q hp hK hw hm⟩

end HarmonicMeasure.Potential

