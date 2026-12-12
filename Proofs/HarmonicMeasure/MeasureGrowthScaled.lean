module

public import HarmonicMeasure.MeasureGrowth

@[expose] public section

/-!
Dimension estimates under countable localisation. Rescaling removes a finite positive growth coefficient. Absolute continuity on countably many restrictions gives absolute continuity on their union.
-/

open Set MeasureTheory Metric
open scoped ENNReal NNReal
noncomputable section
namespace HarmonicMeasure
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem absolutelyContinuous_hausdorff_of_scaled_ball_growth (μ : Measure X)
    (F : Set X) (hF : MeasurableSet F) {d : ℝ≥0} {R : ℝ} {C : ℝ≥0∞}
    (hd : 0 < (d : ℝ)) (hR : 0 < R) (hC : C ≠ 0) (hCtop : C ≠ ⊤)
    (hbound : ∀ x ∈ F, ∀ r : ℝ, 0 < r → r < R →
      μ (ball x r) ≤ C * ENNReal.ofReal r ^ (d : ℝ)) :
    μ.restrict F ≪ Measure.hausdorffMeasure (d : ℝ) := by
  let ν : Measure X := C⁻¹ • μ
  have hnorm : ∀ x ∈ F, ∀ r : ℝ, 0 < r → r < R →
      ν (ball x r) ≤ ENNReal.ofReal r ^ (d : ℝ) := by
    intro x hx r hr hrR
    simp only [ν, Measure.smul_apply, smul_eq_mul]
    have hi : C⁻¹ * μ (ball x r) ≤ C⁻¹ * (C * ENNReal.ofReal r ^ (d : ℝ)) := by
      gcongr
      exact hbound x hx r hr hrR
    exact hi.trans_eq (ENNReal.inv_mul_cancel_left hC hCtop)
  have hac : μ ≪ ν := Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr hCtop)
  have hacF : μ.restrict F ≪ ν.restrict F := by
    apply Measure.AbsolutelyContinuous.mk
    intro s hs hzero
    rw [Measure.restrict_apply hs] at hzero ⊢
    exact hac hzero
  exact hacF.trans (absolutelyContinuous_hausdorff_of_uniform_ball_growth ν F hF hd hR hnorm)

theorem absolutelyContinuous_of_countable_restrict_cover (μ ν : Measure X)
    (F : ℕ → Set X) (hcover : μ (⋃ n, F n)ᶜ = 0)
    (hac : ∀ n, μ.restrict (F n) ≪ ν) : μ ≪ ν := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hzero
  have hpart : ∀ n, μ (s ∩ F n) = 0 := by
    intro n
    have hi := hac n hzero
    simpa only [Measure.restrict_apply hs] using hi
  have hsub : s ⊆ (⋃ n, F n)ᶜ ∪ ⋃ n, s ∩ F n := by
    intro x hx
    by_cases hxc : x ∈ ⋃ n, F n
    · obtain ⟨n, hxn⟩ := mem_iUnion.mp hxc
      exact Or.inr (mem_iUnion.mpr ⟨n, hx, hxn⟩)
    · exact Or.inl hxc
  exact measure_mono_null hsub (measure_union_null hcover (measure_iUnion_null hpart))

theorem absolutelyContinuous_hausdorff_of_countable_scaled_ball_growth
    (μ : Measure X) (F : ℕ → Set X) (hF : ∀ n, MeasurableSet (F n))
    {d : ℝ≥0} (hd : 0 < (d : ℝ)) (R : ℕ → ℝ) (C : ℕ → ℝ≥0∞)
    (hR : ∀ n, 0 < R n) (hC : ∀ n, C n ≠ 0) (hCtop : ∀ n, C n ≠ ⊤)
    (hcover : μ (⋃ n, F n)ᶜ = 0)
    (hbound : ∀ n, ∀ x ∈ F n, ∀ r : ℝ, 0 < r → r < R n →
      μ (ball x r) ≤ C n * ENNReal.ofReal r ^ (d : ℝ)) :
    μ ≪ Measure.hausdorffMeasure (d : ℝ) := by
  apply absolutelyContinuous_of_countable_restrict_cover μ _ F hcover
  intro n
  exact absolutelyContinuous_hausdorff_of_scaled_ball_growth μ (F n) (hF n)
    hd (hR n) (hC n) (hCtop n) (hbound n)

theorem le_upperHausdorffDim_of_countable_scaled_ball_growth
    (μ : Measure X) (hμ : μ ≠ 0) (F : ℕ → Set X) (hF : ∀ n, MeasurableSet (F n))
    {d : ℝ≥0} (hd : 0 < (d : ℝ)) (R : ℕ → ℝ) (C : ℕ → ℝ≥0∞)
    (hR : ∀ n, 0 < R n) (hC : ∀ n, C n ≠ 0) (hCtop : ∀ n, C n ≠ ⊤)
    (hcover : μ (⋃ n, F n)ᶜ = 0)
    (hbound : ∀ n, ∀ x ∈ F n, ∀ r : ℝ, 0 < r → r < R n →
      μ (ball x r) ≤ C n * ENNReal.ofReal r ^ (d : ℝ)) :
    (d : ℝ≥0∞) ≤ upperHausdorffDim μ :=
  le_upperHausdorffDim_of_ac_hausdorff hμ
    (absolutelyContinuous_hausdorff_of_countable_scaled_ball_growth
      μ F hF hd R C hR hC hCtop hcover hbound)

end HarmonicMeasure
