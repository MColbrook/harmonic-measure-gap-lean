module

public import HeatTailCompactification
public import HeatOperator

@[expose] public section


/-! Identification of the genuine compact-parameter integral with the actual
positive-time heat tail. Tonelli and the actual inverse-time pushforward are
used before passing from extended integrals to Bochner integrals. -/

noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.Reduction
open scoped Topology ContDiff ENNReal

namespace HarmonicMeasure.Heat

theorem kernel_eq_time_profile (d : ℕ) {t : ℝ} (ht : 0 < t)
    (z : Ambient d) :
    kernel d t z = t ^ (-(d : ℝ) / 2) * heatTailProfile d t⁻¹ z := by
  have he : -‖z‖ ^ 2 / (4 * t) = -t⁻¹ * ‖z‖ ^ 2 / 4 := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  unfold kernel heatTailProfile
  rw [Real.mul_rpow (by positivity : 0 ≤ 4 * Real.pi) ht.le, he]
  ring

theorem heatTailProfile_pos (d : ℕ) (u : ℝ) (z : Ambient d) :
    0 < heatTailProfile d u z := by
  unfold heatTailProfile
  positivity

theorem lintegral_heatTailParameterMeasure (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ] {τ : ℝ} (hτ : 0 < τ)
    (x : Ambient d) :
    (∫⁻ p : ℝ × Ambient d,
      ENNReal.ofReal (heatTailProfile d p.1 (x - p.2))
      ∂heatTailParameterMeasure d μ τ) = regularizedPotential d μ τ x := by
  let _ := isFinite_heatTimeTailMeasure d hd hτ
  let _ := isFinite_inverseHeatTimeTailMeasure d hd hτ
  have hm : Measurable (fun p : ℝ × Ambient d =>
      ENNReal.ofReal (heatTailProfile d p.1 (x - p.2))) := by
    unfold heatTailProfile
    fun_prop
  have hw : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (-(d : ℝ) / 2))) := by
    fun_prop
  unfold heatTailParameterMeasure
  rw [lintegral_prod _ hm.aemeasurable]
  unfold inverseHeatTimeTailMeasure
  rw [lintegral_map hm.lintegral_prod_right' measurable_inv]
  unfold heatTimeTailMeasure
  have hg : Measurable (fun t : ℝ =>
      ∫⁻ y, ENNReal.ofReal (heatTailProfile d t⁻¹ (x - y)) ∂μ) :=
    (hm.lintegral_prod_right' (ν := μ)).comp measurable_inv
  change (∫⁻ t, (∫⁻ y, ENNReal.ofReal (heatTailProfile d t⁻¹ (x - y)) ∂μ)
    ∂(volume.restrict (Ioi τ)).withDensity
      (fun t : ℝ => ENNReal.ofReal (t ^ (-(d : ℝ) / 2)))) = _
  rw [lintegral_withDensity_eq_lintegral_mul (volume.restrict (Ioi τ)) hw hg]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := lt_trans hτ ht
  change ENNReal.ofReal (t ^ (-(d : ℝ) / 2)) *
    (∫⁻ y, ENNReal.ofReal (heatTailProfile d t⁻¹ (x - y)) ∂μ) =
      ENNReal.ofReal (density d μ t x)
  rw [ofReal_density d μ ht0]
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro y
  rw [kernel_eq_time_profile d ht0, ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _)]

theorem regularizedPotential_eq_ofReal_compactifiedHeatTail (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ] {τ : ℝ} (hτ : 0 < τ)
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0) (x : Ambient d) :
    regularizedPotential d μ τ x = ENNReal.ofReal (compactifiedHeatTail d μ τ x) := by
  let _ := isFinite_heatTailParameterMeasure d hd μ hτ
  have hc : Continuous (fun p : ℝ × Ambient d => heatTailProfile d p.1 (x - p.2)) := by
    unfold heatTailProfile
    fun_prop
  have hi := integrable_continuous_of_compact_carried
    (heatTailParameterMeasure d μ τ) (Icc (0 : ℝ) τ⁻¹ ×ˢ K)
    (isCompact_Icc.prod hK) (heatTailParameterMeasure_carried d hd μ hτ K hK hμ) hc
  exact (lintegral_heatTailParameterMeasure d hd μ hτ x).symm.trans
    (ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun p => (heatTailProfile_pos d p.1 (x - p.2)).le)).symm

theorem compactifiedHeatTail_nonneg (d : ℕ) (μ : Measure (Ambient d))
    (τ : ℝ) (x : Ambient d) : 0 ≤ compactifiedHeatTail d μ τ x :=
  integral_nonneg (fun p => (heatTailProfile_pos d p.1 (x - p.2)).le)

theorem regularizedPotential_toReal_eq_compactifiedHeatTail (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ] {τ : ℝ} (hτ : 0 < τ)
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0) (x : Ambient d) :
    (regularizedPotential d μ τ x).toReal = compactifiedHeatTail d μ τ x := by
  rw [regularizedPotential_eq_ofReal_compactifiedHeatTail d hd μ hτ K hK hμ x,
    ENNReal.toReal_ofReal (compactifiedHeatTail_nonneg d μ τ x)]

theorem regularizedPotential_contDiff (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ] {τ : ℝ} (hτ : 0 < τ)
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => (regularizedPotential d μ τ x).toReal) := by
  have he : (fun x => (regularizedPotential d μ τ x).toReal) =
      compactifiedHeatTail d μ τ :=
    funext (regularizedPotential_toReal_eq_compactifiedHeatTail d hd μ hτ K hK hμ)
  rw [he]
  exact compactifiedHeatTail_contDiff d hd μ hτ K hK hμ

theorem regularizedPotential_ne_top_of_compact_source (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ] {τ : ℝ} (hτ : 0 < τ)
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0) (x : Ambient d) :
    regularizedPotential d μ τ x ≠ ⊤ := by
  rw [regularizedPotential_eq_ofReal_compactifiedHeatTail d hd μ hτ K hK hμ x]
  exact ENNReal.ofReal_ne_top


end HarmonicMeasure.Heat
