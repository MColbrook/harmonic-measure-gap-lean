module

public import HeatTailSmooth
public import HeatOperator
public import HeatBoundedDifferentiation

@[expose] public section


/-! Actual heat-tail semigroup and finite-time decomposition, including
atomic sources. The Tonelli/time-translation proof extends the already
checked HeatOperator proof to arbitrary nonnegative starting times.
No bounded full potential or finite Newtonian energy hypothesis is used. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ENNReal

namespace HarmonicMeasure.Heat

theorem regularizedPotential_measurable (d : ℕ)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ] (τ : ℝ) :
    Measurable (regularizedPotential d μ τ) := by
  have hm : Measurable (fun p : Ambient d × ℝ => ENNReal.ofReal (density d μ p.2 p.1)) :=
    ((density_joint_measurable d μ).comp (measurable_snd.prodMk measurable_fst)).ennreal_ofReal
  exact hm.lintegral_prod_right (ν := volume.restrict (Ioi τ))

theorem heatOperator_regularizedPotential (d : ℕ)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ] {t τ : ℝ} (ht : 0 < t) (hτ : 0 ≤ τ)
    (x : Ambient d) :
    heatOperator d t (regularizedPotential d μ τ) x = regularizedPotential d μ (τ + t) x := by
  have hm : Measurable (fun p : Ambient d × ℝ =>
      ENNReal.ofReal (kernel d t (x - p.1)) * ENNReal.ofReal (density d μ p.2 p.1)) := by
    have hleft : Measurable (fun p : Ambient d × ℝ => ENNReal.ofReal (kernel d t (x - p.1))) := by
      unfold kernel
      fun_prop
    exact hleft.mul (((density_joint_measurable d μ).comp
      (measurable_snd.prodMk measurable_fst)).ennreal_ofReal)
  unfold heatOperator regularizedPotential
  calc
    _ = ∫⁻ y, ∫⁻ s in Ioi τ, ENNReal.ofReal (kernel d t (x - y)) *
        ENNReal.ofReal (density d μ s y) := by
      apply lintegral_congr_ae
      exact ae_of_all _ fun y => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ = ∫⁻ s in Ioi τ, ∫⁻ y, ENNReal.ofReal (kernel d t (x - y)) *
        ENNReal.ofReal (density d μ s y) := lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ s in Ioi τ, ENNReal.ofReal (density d μ (t + s) x) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact heatOperator_density d μ ht (lt_of_le_of_lt hτ hs) x
    _ = _ := by
      let F : ℝ → ℝ≥0∞ := fun b => ENNReal.ofReal (density d μ b x)
      have hh := lintegral_add_right_eq_self (μ := (volume : Measure ℝ)) ((Ioi (τ + t)).indicator F) t
      have heq : (fun s => (Ioi (τ + t)).indicator F (s + t)) =
          (Ioi τ).indicator (fun s => F (t + s)) := by
        funext s
        by_cases hs : s ∈ Ioi τ
        · have hst : s + t ∈ Ioi (τ + t) := by
            simp only [mem_Ioi] at *
            linarith
          rw [Set.indicator_of_mem hst, Set.indicator_of_mem hs]
          exact congrArg F (add_comm s t)
        · have hst : s + t ∉ Ioi (τ + t) := by
            simp only [mem_Ioi] at *
            linarith
          rw [Set.indicator_of_notMem hst, Set.indicator_of_notMem hs]
      rw [heq, lintegral_indicator measurableSet_Ioi, lintegral_indicator measurableSet_Ioi] at hh
      exact hh

theorem realHeat_regularizedPotential (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    {t τ : ℝ} (ht : 0 < t) (hτ : 0 < τ) (x : Ambient d) :
    Integrable (fun y => kernel d t (x - y) * (regularizedPotential d μ τ y).toReal) ∧
      realHeat d t (fun y => (regularizedPotential d μ τ y).toReal) x =
        (regularizedPotential d μ (τ + t) x).toReal := by
  have hτfin (y : Ambient d) : regularizedPotential d μ τ y ≠ ⊤ :=
    regularizedPotential_ne_top_of_compact_source d hd μ hτ K hK hμ y
  have hnext : regularizedPotential d μ (τ + t) x ≠ ⊤ :=
    regularizedPotential_ne_top_of_compact_source d hd μ (add_pos hτ ht) K hK hμ x
  have hm : Measurable (fun y => kernel d t (x - y) * (regularizedPotential d μ τ y).toReal) :=
    (((kernel_contDiff d t).continuous.comp (continuous_const.sub continuous_id)).measurable).mul
      (regularizedPotential_measurable d μ τ).ennreal_toReal
  have h0 (y : Ambient d) : 0 ≤ kernel d t (x - y) * (regularizedPotential d μ τ y).toReal :=
    mul_nonneg (kernel_pos d ht _).le ENNReal.toReal_nonneg
  have he : (∫⁻ y, ENNReal.ofReal (kernel d t (x - y) * (regularizedPotential d μ τ y).toReal)) =
      regularizedPotential d μ (τ + t) x := by
    calc
      _ = heatOperator d t (regularizedPotential d μ τ) x := by
        apply lintegral_congr_ae
        exact ae_of_all _ fun y => by
          change ENNReal.ofReal (kernel d t (x - y) * (regularizedPotential d μ τ y).toReal) =
            ENNReal.ofReal (kernel d t (x - y)) * regularizedPotential d μ τ y
          rw [ENNReal.ofReal_mul (kernel_pos d ht _).le, ENNReal.ofReal_toReal (hτfin y)]
      _ = _ := heatOperator_regularizedPotential d μ ht hτ.le x
  have hi : Integrable (fun y => kernel d t (x - y) * (regularizedPotential d μ τ y).toReal) :=
    ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)).mpr
      (by rw [he]; exact lt_top_iff_ne_top.mpr hnext)⟩
  refine ⟨hi, ?_⟩
  have hEq : ENNReal.ofReal (realHeat d t (fun y => (regularizedPotential d μ τ y).toReal) x) =
      regularizedPotential d μ (τ + t) x :=
    (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0)).trans he
  have hR : 0 ≤ realHeat d t (fun y => (regularizedPotential d μ τ y).toReal) x :=
    integral_nonneg h0
  simpa only [ENNReal.toReal_ofReal hR] using congrArg ENNReal.toReal hEq

theorem regularizedPotential_add_Ioc (d : ℕ) (μ : Measure (Ambient d))
    {τ σ : ℝ} (hτσ : τ ≤ σ) (x : Ambient d) :
    regularizedPotential d μ τ x =
      (∫⁻ s in Ioc τ σ, ENNReal.ofReal (density d μ s x)) + regularizedPotential d μ σ x := by
  have hset : Ioc τ σ ∪ Ioi σ = Ioi τ := by
    ext s
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (hs | hs)
      · exact hs.1
      · exact lt_of_le_of_lt hτσ hs
    · intro hs
      by_cases h : s ≤ σ
      · exact Or.inl ⟨hs, h⟩
      · exact Or.inr (lt_of_not_ge h)
  have hdis : Disjoint (Ioc τ σ) (Ioi σ) := by
    apply disjoint_left.mpr
    intro s hs ht
    exact (not_lt_of_ge hs.2) ht
  unfold regularizedPotential
  rw [←hset, lintegral_union measurableSet_Ioi hdis]

theorem regularizedPotential_toReal_sub_eq_integral (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    {τ σ : ℝ} (hτ : 0 < τ) (hτσ : τ ≤ σ) (x : Ambient d) :
    IntervalIntegrable (fun s => density d μ s x) volume τ σ ∧
      (regularizedPotential d μ τ x).toReal - (regularizedPotential d μ σ x).toReal =
        ∫ s in τ..σ, density d μ s x := by
  have hτfin := regularizedPotential_ne_top_of_compact_source d hd μ hτ K hK hμ x
  have hσfin := regularizedPotential_ne_top_of_compact_source d hd μ (hτ.trans_le hτσ) K hK hμ x
  have hpart : (∫⁻ s in Ioc τ σ, ENNReal.ofReal (density d μ s x)) ≠ ⊤ :=
    ne_top_of_le_ne_top hτfin (lintegral_mono_set (fun _ hs => hs.1))
  have hm : Measurable (fun s : ℝ => density d μ s x) :=
    (density_joint_measurable d μ).comp (measurable_id.prodMk measurable_const)
  have h0 : ∀ᵐ s ∂volume.restrict (Ioc τ σ), 0 ≤ density d μ s x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact integral_nonneg (fun y => (kernel_pos d (hτ.trans hs.1) (x - y)).le)
  have hi : Integrable (fun s => density d μ s x) (volume.restrict (Ioc τ σ)) :=
    ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal h0).mpr (lt_top_iff_ne_top.mpr hpart)⟩
  have he := congrArg ENNReal.toReal (regularizedPotential_add_Ioc d μ hτσ x)
  rw [ENNReal.toReal_add hpart hσfin,
    ←ofReal_integral_eq_lintegral_ofReal hi h0,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae h0)] at he
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hτσ).mpr hi, ?_⟩
  rw [intervalIntegral.integral_of_le hτσ]
  linarith


end HarmonicMeasure.Heat
