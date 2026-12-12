module

public import HarmonicMeasure.Reduction.WeakFirstMoment

@[expose] public section


/-!
Converts the source's good/bad-region integral estimates into first-moment
uniform integrability of the actual weighted pushforward laws.  The geometric
trimming estimate remains an explicit analytic input on the original space.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace HarmonicMeasure.Reduction

variable {X : Type*} [MeasurableSpace X]

def weightedProbability (μ : Measure X) (w h : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hi : Integrable w μ) (hZ : 0 < totalWeight μ w)
    (hh : Measurable h) : ProbabilityMeasure ℝ :=
  ⟨weightedLaw μ w h, weightedLaw_isProbability μ w h hw hi hZ hh⟩

theorem integrable_weighted_abs_of_control (μ : Measure X) (w h J : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hm : Measurable w) (hh : Measurable h)
    (C : ℝ) (hJ : Integrable J μ)
    (hsize : ∀ x, w x * |h x| ≤ C * J x) :
    Integrable (fun x => w x * |h x|) μ := by
  apply (hJ.const_mul C).mono'
    (hm.mul (continuous_abs.measurable.comp hh)).aestronglyMeasurable
  filter_upwards [] with x
  change |w x * (|h x|)| ≤ C * J x
  rw [abs_of_nonneg (mul_nonneg (hw x) (abs_nonneg _))]
  exact hsize x

theorem tailMoment_le_badControl (μ : Measure X) (w h J : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hm : Measurable w) (hZ : 0 < totalWeight μ w)
    (hh : Measurable h) (C : ℝ) (hJ : Integrable J μ)
    (hsize : ∀ x, w x * |h x| ≤ C * J x)
    (A : Set X) (hA : MeasurableSet A) (M R : ℝ) (hMR : M ≤ R)
    (hgood : ∀ x ∈ A, |h x| ≤ M) :
    tailMoment (weightedLaw μ w h) R ≤
      (totalWeight μ w)⁻¹ * (C * ∫ x in Aᶜ, J x ∂μ) := by
  have hi := integrable_weighted_abs_of_control μ w h J hw hm hh C hJ hsize
  apply (tailMoment_le_badRegion μ w h hw hm hZ hh hi A hA M R hMR hgood).trans
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hZ.le)
  rw [← integral_const_mul]
  exact integral_mono hi.integrableOn ((hJ.const_mul C).integrableOn) hsize

theorem normalized_trim_implies_firstMomentTailUI
    (μ : ℕ → Measure X) (w h J : ℕ → X → ℝ)
    (hw : ∀ n x, 0 ≤ w n x) (hm : ∀ n, Measurable (w n))
    (hi : ∀ n, Integrable (w n) (μ n)) (hZ : ∀ n, 0 < totalWeight (μ n) (w n))
    (hh : ∀ n, Measurable (h n)) (C : ℝ) (hC : 0 ≤ C)
    (hJ : ∀ n, Integrable (J n) (μ n))
    (hsize : ∀ n x, w n x * |h n x| ≤ C * J n x)
    (ℓ : ℕ → ℝ) (hℓ : ∀ n, 0 < ℓ n) (κ : ℝ) (hκ : 0 < κ)
    (hZlim : Tendsto (fun n => totalWeight (μ n) (w n) / ℓ n) atTop (𝓝 κ))
    (htrim : ∀ η : ℝ, 0 < η → ∃ M : ℝ, 0 ≤ M ∧ ∃ A : ℕ → Set X,
      (∀ n, MeasurableSet (A n)) ∧ (∀ n, ∀ x ∈ A n, |h n x| ≤ M) ∧
      ∀ᶠ n in atTop, (∫ x in (A n)ᶜ, J n x ∂μ n) / ℓ n ≤ η) :
    FirstMomentTailUI (fun n => weightedProbability (μ n) (w n) (h n)
      (hw n) (hi n) (hZ n) (hh n)) := by
  intro ε hε
  let η : ℝ := ε * κ / (2 * (C + 1))
  have hη : 0 < η := div_pos (mul_pos hε hκ) (by positivity)
  have hηeq : 2 * (C + 1) * η = ε * κ := by
    dsimp [η]
    field_simp
  have hcal : C * η ≤ ε * κ / 2 := by nlinarith
  obtain ⟨M, hM, A, hA, hgood, hbad⟩ := htrim η hη
  have hZlb : ∀ᶠ n in atTop, κ / 2 < totalWeight (μ n) (w n) / ℓ n :=
    (tendsto_order.mp hZlim).1 _ (by linarith)
  refine ⟨max 1 M, le_max_left _ _, ?_⟩
  filter_upwards [hbad, hZlb] with n hn hzn
  have hB := (div_le_iff₀ (hℓ n)).mp hn
  have hL : (κ / 2) * ℓ n ≤ totalWeight (μ n) (w n) :=
    ((lt_div_iff₀ (hℓ n)).mp hzn).le
  have hCS : C * (∫ x in (A n)ᶜ, J n x ∂μ n) ≤
      ε * totalWeight (μ n) (w n) := by
    calc
      C * (∫ x in (A n)ᶜ, J n x ∂μ n) ≤ C * (η * ℓ n) :=
        mul_le_mul_of_nonneg_left hB hC
      _ = (C * η) * ℓ n := by ring
      _ ≤ (ε * κ / 2) * ℓ n := mul_le_mul_of_nonneg_right hcal (hℓ n).le
      _ = ε * ((κ / 2) * ℓ n) := by ring
      _ ≤ ε * totalWeight (μ n) (w n) := mul_le_mul_of_nonneg_left hL hε.le
  have ht := tailMoment_le_badControl (μ n) (w n) (h n) (J n)
    (hw n) (hm n) (hZ n) (hh n) C (hJ n) (hsize n)
    (A n) (hA n) M (max 1 M) (le_max_right _ _) (hgood n)
  change tailMoment (weightedLaw (μ n) (w n) (h n)) (max 1 M) ≤ ε
  apply ht.trans
  calc
    (totalWeight (μ n) (w n))⁻¹ * (C * ∫ x in (A n)ᶜ, J n x ∂μ n) ≤
        (totalWeight (μ n) (w n))⁻¹ * (ε * totalWeight (μ n) (w n)) :=
      mul_le_mul_of_nonneg_left hCS (inv_nonneg.mpr (hZ n).le)
    _ = ε := by field_simp [(hZ n).ne']

end HarmonicMeasure.Reduction

