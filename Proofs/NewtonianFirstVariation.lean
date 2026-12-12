module

public import NewtonianCapacityComparison

@[expose] public section


/-! Actual first variation of the probability-energy minimum.
The competitors are genuine convex combinations of measures. Their energy
polynomial is derived from the positive-kernel bilinear identities, and the
one-sided variation is justified by an actual vanishing positive sequence. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ENNReal

namespace HarmonicMeasure.Potential

theorem linear_nonneg_of_quadratic_nonneg (a b : ℝ)
    (h : ∀ s : ℝ, 0 < s → s < 1 → 0 ≤ s * a + s ^ 2 * b) : 0 ≤ a := by
  let s : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  have hs0 (n : ℕ) : 0 < s n := by dsimp [s]; positivity
  have hs1 (n : ℕ) : s n < 1 := by
    dsimp [s]
    apply (div_lt_one (by positivity : 0 < (n : ℝ) + 2)).mpr
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hpos (n : ℕ) : 0 ≤ a + s n * b := by
    have hn := h (s n) (hs0 n) (hs1 n)
    have he : s n * a + s n ^ 2 * b = s n * (a + s n * b) := by ring
    rw [he] at hn
    exact nonneg_of_mul_nonneg_right hn (hs0 n)
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  have hs : Tendsto s atTop (𝓝 0) := by
    simpa only [s, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hn
  have hl : Tendsto (fun n => a + s n * b) atTop (𝓝 a) := by
    simpa only [zero_mul, add_zero] using tendsto_const_nhds.add (hs.mul_const b)
  exact ge_of_tendsto' hl hpos

theorem newtonianEnergy_two_scaled_measures (d : ℕ) (a b : ℝ≥0∞)
    (μ ν : Measure (Euclidean d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    newtonianEnergy d (a • μ + b • ν) =
      a ^ 2 * newtonianEnergy d μ + 2 * a * b * newtonianMixedEnergy d μ ν +
        b ^ 2 * newtonianEnergy d ν := by
  let _ : IsFiniteMeasure (a • μ) := ⟨by simp only [Measure.smul_apply, smul_eq_mul]; finiteness⟩
  let _ : IsFiniteMeasure (b • ν) := ⟨by simp only [Measure.smul_apply, smul_eq_mul]; finiteness⟩
  rw [newtonianEnergy_add, newtonianEnergy_smul, newtonianEnergy_smul,
    newtonianMixedEnergy_smul_left, newtonianMixedEnergy_smul_right]
  ring

theorem newtonianEnergy_real_convexCombination (d : ℕ) (hd : 3 ≤ d)
    (μ ν : Measure (Euclidean d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hIμ : newtonianEnergy d μ ≠ ⊤) (hIν : newtonianEnergy d ν ≠ ⊤)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (newtonianEnergy d (ENNReal.ofReal (1 - s) • μ + ENNReal.ofReal s • ν)).toReal =
      (1 - s) ^ 2 * (newtonianEnergy d μ).toReal +
        2 * (1 - s) * s * (newtonianMixedEnergy d μ ν).toReal +
        s ^ 2 * (newtonianEnergy d ν).toReal := by
  have hM := newtonianMixedEnergy_ne_top_of_finite_energy d hd μ ν hIμ hIν
  rw [newtonianEnergy_two_scaled_measures d _ _ μ ν ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hs1), ENNReal.toReal_ofReal hs0]

theorem newtonianMixedEnergy_ge_minimum_firstVariation
    (d : ℕ) (hd : 3 ≤ d) (K : Set (Euclidean d))
    (μ ν : ProbabilityMeasure (Euclidean d))
    (hμs : (μ : Measure (Euclidean d)) Kᶜ = 0)
    (hνs : (ν : Measure (Euclidean d)) Kᶜ = 0)
    (hIμ : newtonianEnergy d (μ : Measure (Euclidean d)) ≠ ⊤)
    (hIν : newtonianEnergy d (ν : Measure (Euclidean d)) ≠ ⊤)
    (hmin : ∀ ρ : ProbabilityMeasure (Euclidean d),
      (ρ : Measure (Euclidean d)) Kᶜ = 0 →
        newtonianEnergy d (μ : Measure (Euclidean d)) ≤ newtonianEnergy d (ρ : Measure (Euclidean d))) :
    (newtonianEnergy d (μ : Measure (Euclidean d))).toReal ≤
      (newtonianMixedEnergy d (μ : Measure (Euclidean d)) (ν : Measure (Euclidean d))).toReal := by
  have hM := newtonianMixedEnergy_ne_top_of_finite_energy d hd
    (μ : Measure (Euclidean d)) (ν : Measure (Euclidean d)) hIμ hIν
  have hquad : ∀ s : ℝ, 0 < s → s < 1 →
      0 ≤ s * (2 * ((newtonianMixedEnergy d (μ : Measure (Euclidean d))
        (ν : Measure (Euclidean d))).toReal - (newtonianEnergy d (μ : Measure (Euclidean d))).toReal)) +
        s ^ 2 * ((newtonianEnergy d (μ : Measure (Euclidean d))).toReal -
          2 * (newtonianMixedEnergy d (μ : Measure (Euclidean d)) (ν : Measure (Euclidean d))).toReal +
          (newtonianEnergy d (ν : Measure (Euclidean d))).toReal) := by
    intro s hs0 hs1
    let m : Measure (Euclidean d) :=
      ENNReal.ofReal (1 - s) • (μ : Measure (Euclidean d)) + ENNReal.ofReal s • (ν : Measure (Euclidean d))
    have hm : IsProbabilityMeasure m := ⟨by
      simp only [m, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [←ENNReal.ofReal_add (sub_nonneg.mpr hs1.le) hs0.le]
      have hsum : (1 - s) + s = 1 := by ring
      rw [hsum]
      exact ENNReal.ofReal_one⟩
    let ρ : ProbabilityMeasure (Euclidean d) := ⟨m, hm⟩
    have hρs : (ρ : Measure (Euclidean d)) Kᶜ = 0 := by
      change m Kᶜ = 0
      simp only [m, Measure.add_apply, Measure.smul_apply, hμs, hνs, smul_eq_mul, mul_zero, add_zero]
    have hρI : newtonianEnergy d (ρ : Measure (Euclidean d)) ≠ ⊤ := by
      change newtonianEnergy d m ≠ ⊤
      dsimp only [m]
      rw [newtonianEnergy_two_scaled_measures d _ _ _ _ ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
      finiteness
    have hle := ENNReal.toReal_mono hρI (hmin ρ hρs)
    change (newtonianEnergy d (μ : Measure (Euclidean d))).toReal ≤
      (newtonianEnergy d (ENNReal.ofReal (1 - s) • (μ : Measure (Euclidean d)) +
        ENNReal.ofReal s • (ν : Measure (Euclidean d)))).toReal at hle
    rw [newtonianEnergy_real_convexCombination d hd _ _ hIμ hIν hs0.le hs1.le] at hle
    nlinarith [hle]
  have h := linear_nonneg_of_quadratic_nonneg _ _ hquad
  linarith


end HarmonicMeasure.Potential
