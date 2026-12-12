module

public import HeatPotential
public import HarmonicMeasure.CompactSmoothIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section


/-!
# A genuine finite compact parameter measure for the positive-time heat tail

The substitution `u = 1 / t` is implemented as an actual pushforward measure.
Its finiteness follows from Mathlib's improper-integral theorem for `t^a`
with `a < -1`. Compactly carried smooth integration then applies to the
literal smooth profile, including the endpoint `u = 0`. The identification
with the actual heat tail is proved separately, rather than assumed here.

The compact-parameter differentiation theorem is reused from this project's
`CompactSmoothIntegral`, which attributes Mathlib's parametric-integral
arguments to Patrick Massot. No numerical or native-execution trust is used.
-/

noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.Reduction
open scoped Topology ContDiff ENNReal

namespace HarmonicMeasure.Heat

def heatTimeTailMeasure (d : ℕ) (τ : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi τ)).withDensity
    (fun t : ℝ => ENNReal.ofReal (t ^ (-(d : ℝ) / 2)))

theorem isFinite_heatTimeTailMeasure (d : ℕ) (hd : 3 ≤ d)
    {τ : ℝ} (hτ : 0 < τ) : IsFiniteMeasure (heatTimeTailMeasure d τ) := by
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : -(d : ℝ) / 2 < -1 := by linarith
  have hi := integrableOn_Ioi_rpow_of_lt hp hτ
  have hn : ∀ᵐ t ∂volume.restrict (Ioi τ), 0 ≤ t ^ (-(d : ℝ) / 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (le_trans hτ.le ht.le) _
  refine ⟨?_⟩
  simpa only [heatTimeTailMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] using (hasFiniteIntegral_iff_ofReal hn).mp hi.hasFiniteIntegral

theorem heatTimeTailMeasure_ae_gt (d : ℕ) (τ : ℝ) :
    ∀ᵐ t ∂heatTimeTailMeasure d τ, τ < t := by
  exact (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem measurableSet_Ioi)

def inverseHeatTimeTailMeasure (d : ℕ) (τ : ℝ) : Measure ℝ :=
  (heatTimeTailMeasure d τ).map (fun t : ℝ => t⁻¹)

theorem isFinite_inverseHeatTimeTailMeasure (d : ℕ) (hd : 3 ≤ d)
    {τ : ℝ} (hτ : 0 < τ) : IsFiniteMeasure (inverseHeatTimeTailMeasure d τ) := by
  let _ := isFinite_heatTimeTailMeasure d hd hτ
  exact Measure.isFiniteMeasure_map _ _

theorem inverseHeatTimeTailMeasure_ae_mem (d : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᵐ u ∂inverseHeatTimeTailMeasure d τ, u ∈ Icc (0 : ℝ) τ⁻¹ := by
  apply (ae_map_iff (measurable_inv.aemeasurable) measurableSet_Icc).mpr
  filter_upwards [heatTimeTailMeasure_ae_gt d τ] with t ht
  exact ⟨(inv_pos.mpr (lt_trans hτ ht)).le, inv_anti₀ hτ ht.le⟩

def heatTailParameterMeasure (d : ℕ) (μ : Measure (Ambient d)) (τ : ℝ) :
    Measure (ℝ × Ambient d) :=
  (inverseHeatTimeTailMeasure d τ).prod μ

theorem isFinite_heatTailParameterMeasure (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ] {τ : ℝ} (hτ : 0 < τ) :
    IsFiniteMeasure (heatTailParameterMeasure d μ τ) := by
  let _ := isFinite_inverseHeatTimeTailMeasure d hd hτ
  unfold heatTailParameterMeasure
  exact inferInstance

theorem heatTailParameterMeasure_carried (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ] {τ : ℝ} (hτ : 0 < τ)
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0) :
    heatTailParameterMeasure d μ τ (Icc (0 : ℝ) τ⁻¹ ×ˢ K)ᶜ = 0 := by
  let _ := isFinite_inverseHeatTimeTailMeasure d hd hτ
  apply ae_iff.mp
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod hK.measurableSet)).mpr
  filter_upwards [inverseHeatTimeTailMeasure_ae_mem d hτ] with u hu
  filter_upwards [show ∀ᵐ y ∂μ, y ∈ K from ae_iff.mpr hμ] with y hy
  exact ⟨hu, hy⟩

def heatTailProfile (d : ℕ) (u : ℝ) (z : Ambient d) : ℝ :=
  (4 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-u * ‖z‖ ^ 2 / 4)

theorem heatTailProfile_contDiff (d : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Ambient d × (ℝ × Ambient d) =>
      heatTailProfile d p.2.1 (p.1 - p.2.2)) := by
  have hl : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : Ambient d × (ℝ × Ambient d) => p.1 - p.2.2) :=
    contDiff_fst.sub (contDiff_snd.snd)
  have hq := hl.norm_sq (𝕜 := ℝ)
  have hu : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : Ambient d × (ℝ × Ambient d) => p.2.1) := contDiff_snd.fst
  exact contDiff_const.mul ((hu.neg.mul hq).div_const 4).exp

def compactifiedHeatTail (d : ℕ) (μ : Measure (Ambient d)) (τ : ℝ)
    (x : Ambient d) : ℝ :=
  ∫ p : ℝ × Ambient d, heatTailProfile d p.1 (x - p.2)
    ∂heatTailParameterMeasure d μ τ

theorem compactifiedHeatTail_contDiff (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ] {τ : ℝ} (hτ : 0 < τ)
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0) :
    ContDiff ℝ (⊤ : ℕ∞) (compactifiedHeatTail d μ τ) := by
  let _ := isFinite_heatTailParameterMeasure d hd μ hτ
  exact contDiff_infty_integral_of_compact_carried
    (heatTailParameterMeasure d μ τ) (Icc (0 : ℝ) τ⁻¹ ×ˢ K)
    (isCompact_Icc.prod hK) (heatTailParameterMeasure_carried d hd μ hτ K hK hμ)
    (heatTailProfile_contDiff d)


end HarmonicMeasure.Heat
