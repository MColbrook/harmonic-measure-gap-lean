module

public import HeatEnergyPairing

@[expose] public section


/-! Equality of the actual normalized Newtonian energy and actual Dirichlet
energy for the bounded compact source constructed by the variational problem.
The positive-time source pairing is passed to the limit using genuine L2
gradient convergence and actual bounded-potential dominated convergence.
No desired energy identity or quasi-everywhere contact property is assumed. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open HarmonicMeasure.Reduction HarmonicMeasure.Heat BMCompactPDE
open scoped Topology ContDiff ENNReal

namespace HarmonicMeasure.Potential

theorem newtonianPotential_toReal_integrable_of_le_one (d : ℕ)
    (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    (hU : ∀ x, newtonianPotential d μ x ≤ 1) :
    Integrable (fun x => (newtonianPotential d μ x).toReal) μ := by
  apply (integrable_const (1 : ℝ)).mono'
    (newtonianPotential_measurable d μ).ennreal_toReal.aestronglyMeasurable
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤) (hU x)

theorem newtonianEnergy_eq_ofReal_integral_of_le_one (d : ℕ)
    (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    (hU : ∀ x, newtonianPotential d μ x ≤ 1) :
    newtonianEnergy d μ = ENNReal.ofReal (∫ x, (newtonianPotential d μ x).toReal ∂μ) := by
  rw [newtonianEnergy_eq_lintegral_potential,
    ofReal_integral_eq_lintegral_ofReal (newtonianPotential_toReal_integrable_of_le_one d μ hU)
      (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
  apply lintegral_congr
  intro x
  exact (ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by simp) (hU x))).symm

theorem tendsto_integral_regularizedPotential_square_scale
    (d : ℕ) (hd : 3 ≤ d) (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    (K : Set (Euclidean d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    (hU : ∀ x, newtonianPotential d μ x ≤ 1)
    (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (halim : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, (regularizedPotential d μ ((a n) ^ 2) x).toReal ∂μ)
      atTop (𝓝 (∫ x, (newtonianPotential d μ x).toReal ∂μ)) := by
  have htime : Tendsto (fun n => (a n) ^ 2) atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using halim.pow 2,
      Eventually.of_forall fun n => sq_pos_of_pos (ha n)⟩
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
  · exact Eventually.of_forall fun n =>
      (regularizedPotential_contDiff d hd μ (sq_pos_of_pos (ha n)) K hK hμ).continuous.aestronglyMeasurable
  · exact Eventually.of_forall fun n => ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono
        (by simp : (1 : ℝ≥0∞) ≠ ⊤)
        ((regularizedPotential_le d hd μ (sq_nonneg (a n)) x).trans (hU x))
  · exact integrable_const 1
  · exact ae_of_all _ fun x => by
      have h := (ENNReal.continuousAt_toReal
        (ne_top_of_le_ne_top (by simp) (hU x))).tendsto.comp
          ((regularizedPotential_tendsto_zero d hd μ x).comp htime)
      simpa only [Function.comp_def] using h

theorem tendsto_integral_inner_of_eLpNorm_sub_tendsto_zero {d : ℕ}
    {g : Euclidean d → Euclidean d} (hg : MemLp g 2 volume)
    {h : ℕ → Euclidean d → Euclidean d} (hh : ∀ n, MemLp (h n) 2 volume)
    (hlim : Tendsto (fun n => eLpNorm (fun x => h n x - g x) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, inner ℝ (g x) (h n x)) atTop (𝓝 (∫ x, ‖g x‖ ^ 2)) := by
  let G := hg.toLp g
  let H := fun n => (hh n).toLp (h n)
  have hnormeq (n : ℕ) : ‖H n - G‖ =
      (eLpNorm (fun x => h n x - g x) 2 volume).toReal := by
    have hd : MemLp (fun x => h n x - g x) 2 volume := (hh n).sub hg
    have he : H n - G = hd.toLp (fun x => h n x - g x) := rfl
    rw [he, Lp.norm_toLp _ hd]
  have hnorm : Tendsto (fun n => ‖H n - G‖) atTop (𝓝 0) := by
    have h := (ENNReal.continuousAt_toReal (x := 0) (by simp)).tendsto.comp hlim
    simpa only [hnormeq, Function.comp_def, ENNReal.toReal_zero] using h
  have hH : Tendsto H atTop (𝓝 G) := tendsto_iff_norm_sub_tendsto_zero.mpr hnorm
  have hinner : Tendsto (fun n => inner ℝ G (H n)) atTop (𝓝 (inner ℝ G G)) :=
    tendsto_const_nhds.inner hH
  have he (n : ℕ) : (∫ x, inner ℝ (g x) (h n x)) = inner ℝ G (H n) :=
    integral_inner_eq_inner_toLp hg (hh n)
  have hG : inner ℝ G G = ∫ x, ‖g x‖ ^ 2 := by
    rw [real_inner_self_eq_norm_sq, norm_sq_toLp_eq_integral hg]
  rw [←hG]
  simp_rw [he]
  exact hinner

theorem newtonianEnergy_eq_dirichletEnergy
    (d : ℕ) (hd : 3 ≤ d) (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    (K : Set (Euclidean d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    (hU : ∀ x, newtonianPotential d μ x ≤ 1)
    {g : Euclidean d → Euclidean d} (hg : MemLp g 2 volume)
    (hw : HasWeakGradientOn univ (fun x => (newtonianPotential d μ x).toReal) g)
    (hsource : ∀ φ : Euclidean d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ x, φ x ∂μ) = ∫ x, inner ℝ (g x) (gradient φ x)) :
    newtonianEnergy d μ = ENNReal.ofReal (∫ x, ‖g x‖ ^ 2) := by
  let a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have halim : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let h : ℕ → Euclidean d → Euclidean d :=
    fun n => gradient (fun x => (regularizedPotential d μ ((a n) ^ 2) x).toReal)
  have hh (n : ℕ) : MemLp (h n) 2 volume :=
    memLp_gradient_regularizedPotential d hd μ hU hg hw (sq_pos_of_pos (ha n))
  have hleft := tendsto_integral_regularizedPotential_square_scale d hd μ K hK hμ hU a ha halim
  have hright := tendsto_integral_inner_of_eLpNorm_sub_tendsto_zero hg hh
    (tendsto_eLpNorm_gradient_regularizedPotential_sub d hd μ hU hg hw a ha halim)
  have he (n : ℕ) : (∫ x, (regularizedPotential d μ ((a n) ^ 2) x).toReal ∂μ) =
      ∫ x, inner ℝ (g x) (h n x) :=
    integral_regularizedPotential_eq_weakGradient_pairing d hd μ K hK hμ hU hg hw hsource
      (sq_pos_of_pos (ha n))
  have heq := tendsto_nhds_unique (hleft.congr' (Eventually.of_forall he)) hright
  rw [newtonianEnergy_eq_ofReal_integral_of_le_one d μ hU, heq]


end HarmonicMeasure.Potential
