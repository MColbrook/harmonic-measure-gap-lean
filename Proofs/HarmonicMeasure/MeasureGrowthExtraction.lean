module

public import HarmonicMeasure.MeasureCovering
public import HarmonicMeasure.MeasureGrowthScaled
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.RegularityCompacts

@[expose] public section

/-!
# Positive uniform growth below measure Hausdorff dimension

This module proves the small-ball consequence used at manuscript lines156--169
and630--634 directly from the Borel-full-carrier definition of upperHausdorffDim.
The full essential-supremum local-dimension identity is not asserted here.
The covering step reuses the attributed Mathlib Vitali and Hausdorff tools in
MeasureCovering; finite measures on complete second-countable metric spaces
have the required compact inner regularity by pinned Mathlib.
-/

open Set MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace HarmonicMeasure
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable [SecondCountableTopology X]

def smallRadius (n : ℕ) : ℝ := 1/((n : ℝ)+1)

theorem smallRadius_pos (n : ℕ) : 0 < smallRadius n := by
  unfold smallRadius
  positivity

theorem smallRadius_tendsto_zero : Tendsto smallRadius atTop (𝓝 0) := by
  unfold smallRadius
  exact tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop (R := ℝ)))

theorem measurable_ball_mass (μ : Measure X) [SFinite μ] (r : ℝ) :
    Measurable (fun x : X => μ (ball x r)) := by
  have hS : MeasurableSet {z : X × X | dist z.1 z.2 < r} :=
    (isOpen_lt continuous_dist continuous_const).measurableSet
  have hM := measurable_measure_prodMk_left (ν := μ) hS
  convert hM using 1
  funext x
  congr 1
  ext y
  simp only [mem_preimage, mem_setOf_eq, Metric.mem_ball, dist_comm]

def radiusGrowthSet (μ : Measure X) (d : ℝ≥0) (j : ℕ) : Set X :=
  ⋂ n : ℕ, ⋂ (_ : j ≤ n), {x | μ (ball x (smallRadius n)) ≤
    ENNReal.ofReal (smallRadius n) ^ (d : ℝ)}

theorem radiusGrowthSet_measurable (μ : Measure X) [SFinite μ] (d : ℝ≥0) (j : ℕ) :
    MeasurableSet (radiusGrowthSet μ d j) := by
  exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_ball_mass μ (smallRadius n)) measurable_const

theorem exists_smallRadius_between {r : ℝ} (hr : 0 < r) (j : ℕ)
    (hj : r < smallRadius j) :
    ∃ n : ℕ, j ≤ n ∧ r ≤ smallRadius n ∧ smallRadius n ≤ 2*r := by
  let N : ℕ := ⌊1/r⌋₊
  have hNupper : (N : ℝ) ≤ 1/r := Nat.floor_le (by positivity)
  have hNnext : 1/r < (N : ℝ)+1 := Nat.lt_floor_add_one (1/r)
  have hjinv : (j : ℝ)+1 < 1/r := by
    apply (lt_div_iff₀ hr).mpr
    have hi := (lt_div_iff₀ (by positivity : 0 < (j : ℝ)+1)).mp hj
    nlinarith
  have hNj : j+1 ≤ N := by
    by_contra hn
    have hi : N ≤ j := by omega
    have hi' : (N : ℝ) ≤ (j : ℝ) := by exact_mod_cast hi
    linarith
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNge : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  let n : ℕ := N-1
  have hsucc : n+1 = N := by dsimp [n]; omega
  have hn : j ≤ n := by dsimp [n]; omega
  have heq : smallRadius n = 1/(N : ℝ) := by
    unfold smallRadius
    have he : (n : ℝ)+1 = (N : ℝ) := by exact_mod_cast hsucc
    rw [he]
  refine ⟨n, hn, ?_, ?_⟩
  · rw [heq]
    apply (le_div_iff₀ hNpos).mpr
    have hi := (le_div_iff₀ hr).mp hNupper
    nlinarith
  · rw [heq]
    apply (div_le_iff₀ hNpos).mpr
    have hi : 1/r < 2*(N : ℝ) := by linarith
    have hi' := (div_lt_iff₀ hr).mp hi
    nlinarith


def growthBadSet (μ : Measure X) (d : ℝ≥0) : Set X :=
  (⋃ j : ℕ, radiusGrowthSet μ d j)ᶜ

theorem growthBadSet_measurable (μ : Measure X) [SFinite μ] (d : ℝ≥0) :
    MeasurableSet (growthBadSet μ d) :=
  (MeasurableSet.iUnion (radiusGrowthSet_measurable μ d)).compl

theorem growthBadSet_small_ball_mass (μ : Measure X) (d : ℝ≥0) :
    ∀ x ∈ growthBadSet μ d, ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ r < δ ∧
      ENNReal.ofReal r ^ (d : ℝ) ≤ μ (ball x r) := by
  intro x hx δ hδ
  have hevent : ∀ᶠ n : ℕ in atTop, smallRadius n < δ :=
    (tendsto_order.mp smallRadius_tendsto_zero).2 δ hδ
  obtain ⟨j, hj⟩ := eventually_atTop.mp hevent
  have hnot : x ∉ radiusGrowthSet μ d j := by
    intro hi
    exact hx (mem_iUnion.mpr ⟨j, hi⟩)
  simp only [radiusGrowthSet, mem_iInter, mem_setOf_eq] at hnot
  push Not at hnot
  obtain ⟨n, hjn, hn⟩ := hnot
  exact ⟨smallRadius n, smallRadius_pos n, hj n hjn, hn.le⟩

theorem dimH_growthBadSet_le (μ : Measure X) [IsFiniteMeasure μ] (d : ℝ≥0) :
    dimH (growthBadSet μ d) ≤ (d : ℝ≥0∞) :=
  dimH_le_of_small_ball_mass μ (growthBadSet μ d) d (growthBadSet_small_ball_mass μ d)

theorem exists_positive_radiusGrowthSet (μ : Measure X) [IsFiniteMeasure μ]
    (d : ℝ≥0) (h : (d : ℝ≥0∞) < upperHausdorffDim μ) :
    ∃ j : ℕ, μ (radiusGrowthSet μ d j) ≠ 0 := by
  classical
  by_contra hn
  push Not at hn
  have hU : μ (⋃ j : ℕ, radiusGrowthSet μ d j) = 0 := measure_iUnion_null hn
  have hfull : μ (growthBadSet μ d)ᶜ = 0 := by
    simpa only [growthBadSet, compl_compl] using hU
  have hc := upperHausdorffDim_le_of_full (growthBadSet_measurable μ d) hfull
  exact not_lt_of_ge (hc.trans (dimH_growthBadSet_le μ d)) h


theorem radiusGrowthSet_ball_growth (μ : Measure X) (d : ℝ≥0) (j : ℕ)
    (x : X) (hx : x ∈ radiusGrowthSet μ d j) (r : ℝ) (hr : 0 < r)
    (hrR : r < smallRadius j) :
    μ (ball x r) ≤ (2 : ℝ≥0∞) ^ (d : ℝ) * ENNReal.ofReal r ^ (d : ℝ) := by
  obtain ⟨n, hjn, hrn, hnr⟩ := exists_smallRadius_between hr j hrR
  have hgood : μ (ball x (smallRadius n)) ≤ ENNReal.ofReal (smallRadius n) ^ (d : ℝ) :=
    mem_iInter.mp (mem_iInter.mp hx n) hjn
  calc
    μ (ball x r) ≤ μ (ball x (smallRadius n)) := measure_mono (ball_subset_ball hrn)
    _ ≤ ENNReal.ofReal (smallRadius n) ^ (d : ℝ) := hgood
    _ ≤ ENNReal.ofReal (2*r) ^ (d : ℝ) :=
      ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hnr) d.coe_nonneg
    _ = _ := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ d.coe_nonneg]
      norm_num

theorem exists_positive_scaled_growth_set (μ : Measure X) [IsFiniteMeasure μ]
    (d : ℝ≥0) (h : (d : ℝ≥0∞) < upperHausdorffDim μ) :
    ∃ F : Set X, MeasurableSet F ∧ μ F ≠ 0 ∧ ∃ R : ℝ, 0 < R ∧
      ∀ x ∈ F, ∀ r : ℝ, 0 < r → r < R →
        μ (ball x r) ≤ (2 : ℝ≥0∞) ^ (d : ℝ) * ENNReal.ofReal r ^ (d : ℝ) := by
  obtain ⟨j, hj⟩ := exists_positive_radiusGrowthSet μ d h
  exact ⟨radiusGrowthSet μ d j, radiusGrowthSet_measurable μ d j, hj,
    smallRadius j, smallRadius_pos j, radiusGrowthSet_ball_growth μ d j⟩


/-- A finite multiplicative coefficient is absorbed by a strictly larger exponent. -/
theorem exists_radius_absorb_coefficient {s t : ℝ} (hts : t < s)
    {C : ℝ≥0∞} (hC : C ≠ ∞) :
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → r < R →
      C * (ENNReal.ofReal r) ^ s ≤ (ENNReal.ofReal r) ^ t := by
  have hlim : Tendsto (fun r : ℝ => C * (ENNReal.ofReal r) ^ (s - t))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have ho : Tendsto ENNReal.ofReal (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0∞)) := by
      simpa only [ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    exact (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hC (sub_pos.mpr hts)).comp ho
  have he : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      C * (ENNReal.ofReal r) ^ (s - t) < 1 :=
    hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhdsWithin_iff.mp he
  refine ⟨R, hR, ?_⟩
  intro r hr hrR
  have hb : r ∈ Metric.ball (0 : ℝ) R ∩ Set.Ioi (0 : ℝ) := by
    constructor
    · simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr] using hrR
    · exact hr
  have hh : C * (ENNReal.ofReal r) ^ (s - t) ≤ 1 := (hsub hb).le
  have hp : ENNReal.ofReal r ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hr)
  have heq : s = (s - t) + t := by ring
  rw [heq, ENNReal.rpow_add _ _ hp ENNReal.ofReal_ne_top, ← mul_assoc]
  calc
    C * (ENNReal.ofReal r) ^ (s - t) * (ENNReal.ofReal r) ^ t
        ≤ 1 * (ENNReal.ofReal r) ^ t := by gcongr
    _ = (ENNReal.ofReal r) ^ t := one_mul _


/-- The measure-dimension inequality yields a positive Borel set with the exact
unit-coefficient small-ball growth condition used in the paper. -/
theorem exists_positive_uniform_growth_set (μ : Measure X) [IsFiniteMeasure μ]
    (t : ℝ≥0) (ht : (t : ℝ≥0∞) < upperHausdorffDim μ) :
    ∃ F : Set X, MeasurableSet F ∧ μ F ≠ 0 ∧ ∃ R : ℝ, 0 < R ∧
      ∀ x ∈ F, ∀ r : ℝ, 0 < r → r < R →
        μ (Metric.ball x r) ≤ (ENNReal.ofReal r) ^ (t : ℝ) := by
  obtain ⟨s, hts, hs⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp ht
  obtain ⟨F, hF, hpos, R, hR, hgrowth⟩ := exists_positive_scaled_growth_set μ s hs
  have hts' : (t : ℝ) < (s : ℝ) := by exact_mod_cast hts
  have hC : (2 : ℝ≥0∞) ^ (s : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg s.2 (by norm_num)
  obtain ⟨R', hR', hsm⟩ := exists_radius_absorb_coefficient hts' hC
  refine ⟨F, hF, hpos, min R R', lt_min hR hR', ?_⟩
  intro x hx r hr hrR
  exact (hgrowth x hx r hr (lt_of_lt_of_le hrR (min_le_left _ _))).trans
    (hsm r hr (lt_of_lt_of_le hrR (min_le_right _ _)))


/-- Inner regularity preserves the exact growth condition on a positive compact set. -/
theorem exists_positive_compact_uniform_growth_set (μ : Measure X) [IsFiniteMeasure μ]
    [μ.InnerRegular] (t : ℝ≥0) (ht : (t : ℝ≥0∞) < upperHausdorffDim μ) :
    ∃ K : Set X, IsCompact K ∧ μ K ≠ 0 ∧ ∃ R : ℝ, 0 < R ∧
      ∀ x ∈ K, ∀ r : ℝ, 0 < r → r < R →
        μ (Metric.ball x r) ≤ (ENNReal.ofReal r) ^ (t : ℝ) := by
  obtain ⟨F, hF, hmass, R, hR, hgrowth⟩ := exists_positive_uniform_growth_set μ t ht
  obtain ⟨K, hKF, hK, hKmass⟩ := hF.exists_lt_isCompact (pos_iff_ne_zero.mpr hmass)
  exact ⟨K, hK, hKmass.ne', R, hR, fun x hx r hr hrR => hgrowth x (hKF hx) r hr hrR⟩

/-- The compact growth set may be chosen inside any prescribed Borel full carrier. -/
theorem exists_positive_compact_uniform_growth_set_of_full (μ : Measure X)
    [IsFiniteMeasure μ] [μ.InnerRegular] (t : ℝ≥0)
    (ht : (t : ℝ≥0∞) < upperHausdorffDim μ) (S : Set X)
    (hS : MeasurableSet S) (hfull : μ Sᶜ = 0) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ S ∧ μ K ≠ 0 ∧ ∃ R : ℝ, 0 < R ∧
      ∀ x ∈ K, ∀ r : ℝ, 0 < r → r < R →
        μ (Metric.ball x r) ≤ (ENNReal.ofReal r) ^ (t : ℝ) := by
  obtain ⟨F, hF, hmass, R, hR, hgrowth⟩ := exists_positive_uniform_growth_set μ t ht
  have hae : ∀ᵐ x ∂μ, x ∈ S := by
    rw [ae_iff]
    convert hfull using 1
  have heq : μ.restrict S = μ := Measure.restrict_eq_self_of_ae_mem hae
  have hmass' : μ (F ∩ S) ≠ 0 := by
    rw [← Measure.restrict_apply hF, heq]
    exact hmass
  obtain ⟨K, hKF, hK, hKmass⟩ := (hF.inter hS).exists_lt_isCompact
    (pos_iff_ne_zero.mpr hmass')
  exact ⟨K, hK, fun x hx => (hKF hx).2, hKmass.ne', R, hR,
    fun x hx r hr hrR => hgrowth x (hKF hx).1 r hr hrR⟩

end HarmonicMeasure

