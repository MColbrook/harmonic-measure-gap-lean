module

public import CompactDensityEnergy

@[expose] public section


/-! Actual pointwise Newtonian potentials of nonnegative continuous compact
volume densities. The infinite kernel diagonal is discarded only as a
volume-null singleton, and the real integral is proved integrable first.
This does not assert a pointwise real/ENNReal identity for arbitrary atoms. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace HarmonicMeasure.Potential

theorem newtonianFundamental_sub_symm (d : ℕ) (x y : Euclidean d) :
    newtonianFundamental d (x - y) = newtonianFundamental d (y - x) := by
  unfold newtonianFundamental
  rw [norm_sub_rev]

theorem integrable_newtonianFundamental_compact_density (d : ℕ) (hd : 3 ≤ d)
    {f : Euclidean d → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (x : Euclidean d) :
    Integrable (fun y => newtonianFundamental d (x - y) * f y) := by
  apply (integrable_translated_newtonianFundamental_mul d hd hf hc x).congr
  exact ae_of_all _ fun y => by
    change newtonianFundamental d (y - x) * f y = newtonianFundamental d (x - y) * f y
    rw [newtonianFundamental_sub_symm d x y]

theorem newtonianPotential_compactDensityMeasure_eq_ofReal_integral (d : ℕ) (hd : 3 ≤ d)
    {f : Euclidean d → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (h0 : ∀ y, 0 ≤ f y) (x : Euclidean d) :
    newtonianPotential d (compactDensityMeasure d f) x =
      ENNReal.ofReal (∫ y, newtonianFundamental d (x - y) * f y) := by
  let _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hk : Measurable (fun y => newtonianKernel d x y) := by
    unfold newtonianKernel weightedRieszKernel rieszKernel
    fun_prop
  unfold newtonianPotential compactDensityMeasure
  rw [lintegral_withDensity_eq_lintegral_mul volume hf.measurable.ennreal_ofReal hk,
    ofReal_integral_eq_lintegral_ofReal
      (integrable_newtonianFundamental_compact_density d hd hf hc x)
      (ae_of_all _ fun y => mul_nonneg (newtonianFundamental_nonneg d (x - y)) (h0 y))]
  apply lintegral_congr_ae
  have hne : ∀ᵐ y : Euclidean d ∂volume, y ≠ x := by simp [ae_iff]
  filter_upwards [hne] with y hy
  change ENNReal.ofReal (f y) * newtonianKernel d x y =
    ENNReal.ofReal (newtonianFundamental d (x - y) * f y)
  rw [←ofReal_fundamental_eq_kernel_of_ne d hd hy.symm,
    ENNReal.ofReal_mul (newtonianFundamental_nonneg d (x - y))]
  exact mul_comm _ _

theorem newtonianPotential_compactDensityMeasure_ne_top (d : ℕ) (hd : 3 ≤ d)
    {f : Euclidean d → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (h0 : ∀ y, 0 ≤ f y) (x : Euclidean d) :
    newtonianPotential d (compactDensityMeasure d f) x ≠ ⊤ := by
  rw [newtonianPotential_compactDensityMeasure_eq_ofReal_integral d hd hf hc h0 x]
  exact ENNReal.ofReal_ne_top

theorem newtonianPotential_compactDensityMeasure_toReal (d : ℕ) (hd : 3 ≤ d)
    {f : Euclidean d → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (h0 : ∀ y, 0 ≤ f y) (x : Euclidean d) :
    (newtonianPotential d (compactDensityMeasure d f) x).toReal =
      ∫ y, newtonianFundamental d (x - y) * f y := by
  rw [newtonianPotential_compactDensityMeasure_eq_ofReal_integral d hd hf hc h0 x,
    ENNReal.toReal_ofReal (integral_nonneg
      (fun y => mul_nonneg (newtonianFundamental_nonneg d (x - y)) (h0 y)))]


end HarmonicMeasure.Potential
