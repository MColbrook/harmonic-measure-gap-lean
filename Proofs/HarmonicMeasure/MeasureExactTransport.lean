module

public import HarmonicMeasure.MeasureLocalDimension

@[expose] public section


/-!
# Exact-dimensionality under bounded mutual densities

This proves the actual logarithmic local-limit transfer used at manuscript
line784. Both measures are finite Borel measures. The constants are strictly
positive finite real numbers, and the hypotheses are actual measure domination.
Almost-everywhere local limits and ball positivity are transported using the
proved absolute-continuity relation. No local dimension bound is postulated.
-/
noncomputable section
open Set MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

theorem localLogLimit_of_ball_comparison (μ ν : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (x : X) (s C D : ℝ) (hC : 0 < C) (hD : 0 < D)
    (hμpos : ∀ r : ℝ, 0 < r → 0 < μ (ball x r))
    (hνpos : ∀ r : ℝ, 0 < r → 0 < ν (ball x r))
    (hμν : ∀ r : ℝ, 0 < r → (μ (ball x r)).toReal ≤ C*(ν (ball x r)).toReal)
    (hνμ : ∀ r : ℝ, 0 < r → (ν (ball x r)).toReal ≤ D*(μ (ball x r)).toReal)
    (hlim : Tendsto (localLogRatio μ x) (𝓝[>] (0 : ℝ)) (𝓝 s)) :
    Tendsto (localLogRatio ν x) (𝓝[>] (0 : ℝ)) (𝓝 s) := by
  have hinv : Tendsto (fun r : ℝ => (Real.log r)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero
  have hL : Tendsto (fun r : ℝ => Real.log D / Real.log r)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul (Real.log D)
  have hU : Tendsto (fun r : ℝ => -Real.log C / Real.log r)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul (-Real.log C)
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r ∧ r < 1 :=
    (show ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num)))
  have hbounds : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      Real.log D / Real.log r ≤ localLogRatio ν x r - localLogRatio μ x r ∧
      localLogRatio ν x r - localLogRatio μ x r ≤ -Real.log C / Real.log r := by
    filter_upwards [hsmall] with r hr
    have hμr : 0 < (μ (ball x r)).toReal :=
      ENNReal.toReal_pos (hμpos r hr.1).ne' (measure_ne_top μ _)
    have hνr : 0 < (ν (ball x r)).toReal :=
      ENNReal.toReal_pos (hνpos r hr.1).ne' (measure_ne_top ν _)
    have hlμ := Real.log_le_log hμr (hμν r hr.1)
    have hlν := Real.log_le_log hνr (hνμ r hr.1)
    rw [Real.log_mul hC.ne' hνr.ne'] at hlμ
    rw [Real.log_mul hD.ne' hμr.ne'] at hlν
    have hlr : (Real.log r)⁻¹ ≤ 0 := inv_nonpos.mpr (Real.log_neg hr.1 hr.2).le
    have hmμ := mul_le_mul_of_nonpos_right hlμ hlr
    have hmν := mul_le_mul_of_nonpos_right hlν hlr
    dsimp [localLogRatio]
    simp only [div_eq_mul_inv]
    constructor <;> nlinarith [hmμ, hmν]
  have hdiff : Tendsto (fun r : ℝ => localLogRatio ν x r - localLogRatio μ x r)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU
      (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)
  simpa only [sub_add_cancel, zero_add] using hdiff.add hlim

/-- Actual measure domination yields the pointwise real mass bound on every Borel ball. -/
theorem ball_toReal_le_of_measure_domination (μ ν : Measure X) [IsFiniteMeasure ν]
    {C : ℝ} (hC : 0 ≤ C) (hdom : μ ≤ ENNReal.ofReal C • ν) (x : X) (r : ℝ) :
    (μ (ball x r)).toReal ≤ C*(ν (ball x r)).toReal := by
  have hb := Measure.le_iff.mp hdom (ball x r) measurableSet_ball
  simp only [Measure.smul_apply, smul_eq_mul] at hb
  have ht : ENNReal.ofReal C * ν (ball x r) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν _)
  have hreal := ENNReal.toReal_mono ht hb
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] using hreal

/-- Bounded densities in both directions preserve the actual exact dimension,
not merely the upper Hausdorff dimension. -/
theorem IsExactDimensional.of_mutual_domination {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {s : ℝ≥0}
    (h : IsExactDimensional μ s) {C D : ℝ} (hC : 0 < C) (hD : 0 < D)
    (hμν : μ ≤ ENNReal.ofReal C • ν) (hνμ : ν ≤ ENNReal.ofReal D • μ) :
    IsExactDimensional ν s := by
  have hacμν : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul hμν
  have hacνμ : ν ≪ μ := Measure.absolutelyContinuous_of_le_smul hνμ
  constructor
  · intro hz
    have hzν : ν Set.univ = 0 := by simp [hz]
    have hzμ : μ Set.univ = 0 := hacμν hzν
    exact h.1 (Measure.measure_univ_eq_zero.mp hzμ)
  · have hlim : ∀ᵐ x ∂ν, Tendsto (localLogRatio μ x) (𝓝[>] (0 : ℝ)) (𝓝 (s : ℝ)) :=
      hacνμ.ae_le h.2
    have hposμ : ∀ᵐ x ∂ν, ∀ r : ℝ, 0 < r → 0 < μ (ball x r) :=
      hacνμ.ae_le (ae_ball_mass_positive μ)
    filter_upwards [hlim, hposμ, ae_ball_mass_positive ν] with x hx hμx hνx
    exact localLogLimit_of_ball_comparison μ ν x s C D hC hD hμx hνx
      (fun r _ => ball_toReal_le_of_measure_domination μ ν hC.le hμν x r)
      (fun r _ => ball_toReal_le_of_measure_domination ν μ hD.le hνμ x r) hx


/-- The bounded mutual density relation preserves the full exact-dimensionality predicate. -/
theorem isExactDimensional_iff_of_mutual_domination {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {s : ℝ≥0}
    {C D : ℝ} (hC : 0 < C) (hD : 0 < D)
    (hμν : μ ≤ ENNReal.ofReal C • ν) (hνμ : ν ≤ ENNReal.ofReal D • μ) :
    IsExactDimensional μ s ↔ IsExactDimensional ν s :=
  ⟨fun h => h.of_mutual_domination hC hD hμν hνμ,
    fun h => h.of_mutual_domination hD hC hνμ hμν⟩

end HarmonicMeasure

