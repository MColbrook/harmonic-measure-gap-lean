module

public import HarmonicMeasure.MeasureDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-!
Uniform bounds on the mass of small balls give absolute continuity with respect to Hausdorff measure. The argument for Lemma 2.1 uses Mathlib's Hausdorff measure and dimension theory, including Yury Kudryashov's results on diameters and covers.
-/

open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace HarmonicMeasure
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem measure_singleton_zero_of_ball_growth (μ : Measure X) {x : X} {d R : ℝ}
    {C : ℝ≥0∞} (hd : 0 < d) (hR : 0 < R) (hC : C ≠ ⊤)
    (hbound : ∀ r : ℝ, 0 < r → r < R → μ (ball x r) ≤ C * ENNReal.ofReal r ^ d) :
    μ {x} = 0 := by
  have hOf : Tendsto ENNReal.ofReal (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0∞)) :=
    by
    simpa only [ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hp := ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hC hd
  have hlim : Tendsto (fun r : ℝ => C * ENNReal.ofReal r ^ d)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0∞)) := hp.comp hOf
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hlt : ∀ᶠ r : ℝ in 𝓝[>] 0, r < R :=
    (eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds
  have hevent : ∀ᶠ r : ℝ in 𝓝[>] 0, μ {x} ≤ C * ENNReal.ofReal r ^ d := by
    filter_upwards [hpos, hlt] with r hr hrR
    exact (measure_mono (singleton_subset_iff.mpr (mem_ball_self hr))).trans (hbound r hr hrR)
  exact le_antisymm (ge_of_tendsto hlim hevent) bot_le


theorem restricted_diameter_bound_of_uniform_ball_growth (μ : Measure X)
    (F : Set X) (hF : MeasurableSet F) {d : ℝ≥0} {R : ℝ}
    (hd : 0 < (d : ℝ)) (hR : 0 < R)
    (hbound : ∀ x ∈ F, ∀ r : ℝ, 0 < r → r < R →
      μ (ball x r) ≤ ENNReal.ofReal r ^ (d : ℝ)) :
    ∀ s : Set X, ediam s ≤ ENNReal.ofReal (R/4) →
      μ.restrict F s ≤ (2 : ℝ≥0∞) ^ (d : ℝ) * ediam s ^ (d : ℝ) := by
  intro s hs
  rw [Measure.restrict_apply' hF]
  by_cases hT : (s ∩ F).Nonempty
  · obtain ⟨x, hxs, hxF⟩ := hT
    have hDtop : ediam s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs
    by_cases hDzero : ediam s = 0
    · have hsub : s.Subsingleton := ediam_eq_zero_iff.mp hDzero
      have hsubset : s ∩ F ⊆ {x} := by
        intro y hy
        exact mem_singleton_iff.mpr (hsub hy.1 hxs)
      have hatom : μ {x} = 0 := by
        apply measure_singleton_zero_of_ball_growth μ hd hR (C := 1) (by simp)
        intro r hr hrR
        simpa only [one_mul] using hbound x hxF r hr hrR
      rw [measure_mono_null hsubset hatom]
      exact bot_le
    · let r : ℝ := (ediam s).toReal
      have hr : 0 < r := ENNReal.toReal_pos hDzero hDtop
      have hrle : r ≤ R/4 := by
        have hi := ENNReal.toReal_mono ENNReal.ofReal_ne_top hs
        simpa only [ENNReal.toReal_ofReal (by linarith : 0 ≤ R/4)] using hi
      have hsubset : s ∩ F ⊆ ball x (2*r) := by
        intro y hy
        apply mem_ball.mpr
        have hi : dist y x ≤ r := dist_le_diam_of_mem' hDtop hy.1 hxs
        linarith
      calc
        μ (s ∩ F) ≤ μ (ball x (2*r)) := measure_mono hsubset
        _ ≤ ENNReal.ofReal (2*r) ^ (d : ℝ) := hbound x hxF (2*r) (by linarith) (by linarith)
        _ = (2 : ℝ≥0∞) ^ (d : ℝ) * ediam s ^ (d : ℝ) := by
          calc
            ENNReal.ofReal (2*r) ^ (d : ℝ) = ((2 : ℝ≥0∞)*ediam s) ^ (d : ℝ) := by
              congr 1
              dsimp [r]
              rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hDtop]
              norm_num
            _ = _ := ENNReal.mul_rpow_of_nonneg _ _ d.coe_nonneg
  · rw [not_nonempty_iff_eq_empty.mp hT, measure_empty]
    exact bot_le


theorem absolutelyContinuous_hausdorff_of_uniform_ball_growth (μ : Measure X)
    (F : Set X) (hF : MeasurableSet F) {d : ℝ≥0} {R : ℝ}
    (hd : 0 < (d : ℝ)) (hR : 0 < R)
    (hbound : ∀ x ∈ F, ∀ r : ℝ, 0 < r → r < R →
      μ (ball x r) ≤ ENNReal.ofReal r ^ (d : ℝ)) :
    μ.restrict F ≪ Measure.hausdorffMeasure (d : ℝ) := by
  apply absolutelyContinuous_hausdorff_of_scaled_diameter_bound
    (ε := ENNReal.ofReal (R/4)) (C := (2 : ℝ≥0∞) ^ (d : ℝ))
  · exact ENNReal.ofReal_pos.mpr (by linarith)
  · simp
  · exact ENNReal.rpow_ne_top_of_nonneg d.coe_nonneg (by norm_num)
  · exact restricted_diameter_bound_of_uniform_ball_growth μ F hF hd hR hbound

theorem measure_zero_of_dimH_lt_of_uniform_ball_growth (μ : Measure X)
    (F : Set X) (hF : MeasurableSet F) {d : ℝ≥0} {R : ℝ}
    (hd : 0 < (d : ℝ)) (hR : 0 < R)
    (hbound : ∀ x ∈ F, ∀ r : ℝ, 0 < r → r < R →
      μ (ball x r) ≤ ENNReal.ofReal r ^ (d : ℝ))
    {s : Set X} (hdim : dimH s < (d : ℝ≥0∞)) : μ.restrict F s = 0 :=
  measure_zero_of_dimH_lt
    (absolutelyContinuous_hausdorff_of_uniform_ball_growth μ F hF hd hR hbound) hdim

theorem le_restrict_upperHausdorffDim_of_uniform_ball_growth (μ : Measure X)
    (F : Set X) (hF : MeasurableSet F) {d : ℝ≥0} {R : ℝ}
    (hd : 0 < (d : ℝ)) (hR : 0 < R) (hpos : μ F ≠ 0)
    (hbound : ∀ x ∈ F, ∀ r : ℝ, 0 < r → r < R →
      μ (ball x r) ≤ ENNReal.ofReal r ^ (d : ℝ)) :
    (d : ℝ≥0∞) ≤ upperHausdorffDim (μ.restrict F) := by
  apply le_upperHausdorffDim_of_ac_hausdorff
    (fun hz => hpos (Measure.restrict_eq_zero.mp hz))
  exact absolutelyContinuous_hausdorff_of_uniform_ball_growth μ F hF hd hR hbound

theorem le_upperHausdorffDim_of_growth_and_ac (μ ν : Measure X)
    (F : Set X) (hF : MeasurableSet F) {d : ℝ≥0} {R : ℝ}
    (hd : 0 < (d : ℝ)) (hR : 0 < R) (hpos : μ F ≠ 0)
    (hbound : ∀ x ∈ F, ∀ r : ℝ, 0 < r → r < R →
      μ (ball x r) ≤ ENNReal.ofReal r ^ (d : ℝ))
    (hac : μ.restrict F ≪ ν) : (d : ℝ≥0∞) ≤ upperHausdorffDim ν :=
  (le_restrict_upperHausdorffDim_of_uniform_ball_growth μ F hF hd hR hpos hbound).trans
    (upperHausdorffDim_mono_ac hac)

end HarmonicMeasure
