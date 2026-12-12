module

public import HarmonicMeasure.MeasureGrowthExtraction

@[expose] public section


/-!
# Compact growth localization away from a pole

The first geometric step of manuscript Lemma2.1 is proved for actual finite
Borel measures: a positive compact growth set is contained in one closed ball
which excludes the pole. Only compactness, inner regularity and the proved
measure-dimension growth extraction are used. Brownian first-hit domination
and equilibrium identification are separate analytic results.
-/

noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A positive compact set avoiding a pole has a positive compact portion in
one closed ball which itself avoids the pole. -/
theorem exists_positive_compact_in_ball_avoiding (μ : Measure X) {K : Set X}
    (hK : IsCompact K) (hmass : μ K ≠ 0) (p : X) (hp : p ∉ K) :
    ∃ (F : Set X) (c : X) (r : ℝ), IsCompact F ∧ F ⊆ K ∧ μ F ≠ 0 ∧
      F ⊆ closedBall c r ∧ p ∉ closedBall c r ∧ 0 < r := by
  have hrad (c : K) : 0 < dist (c : X) p / 2 := by
    have hne : (c : X) ≠ p := ne_of_mem_of_not_mem c.property hp
    exact half_pos (dist_pos.mpr hne)
  obtain ⟨t, hcover⟩ := hK.elim_finite_subcover
    (fun c : K => ball (c : X) (dist (c : X) p / 2))
    (fun _ => isOpen_ball) (by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hrad ⟨x, hx⟩)⟩)
  have hex : ∃ c ∈ t, μ (K ∩ closedBall (c : X) (dist (c : X) p / 2)) ≠ 0 := by
    by_contra hn
    push Not at hn
    have hzero : μ (⋃ c : (t : Set K), K ∩
        closedBall (c.val : X) (dist (c.val : X) p / 2)) = 0 := by
      apply measure_iUnion_null
      intro c
      exact hn c.val c.property
    apply hmass
    apply measure_mono_null (t := ⋃ c : (t : Set K), K ∩
      closedBall (c.val : X) (dist (c.val : X) p / 2)) _ hzero
    intro x hx
    have hcov : ∃ c ∈ t, x ∈ ball (c : X) (dist (c : X) p / 2) := by
      simpa only [mem_iUnion, exists_prop] using hcover hx
    obtain ⟨c, hc, hxball⟩ := hcov
    exact mem_iUnion.mpr ⟨⟨c, hc⟩, hx, ball_subset_closedBall hxball⟩
  obtain ⟨c, hc, hcmass⟩ := hex
  refine ⟨K ∩ closedBall (c : X) (dist (c : X) p / 2), c,
    dist (c : X) p / 2, hK.inter_right isClosed_closedBall,
    inter_subset_left, hcmass, inter_subset_right, ?_, hrad c⟩
  intro hpball
  have hh : dist (c : X) p ≤ dist (c : X) p / 2 := by
    simpa only [mem_closedBall, dist_comm] using hpball
  have := hrad c
  linarith


/-- The measure-dimension growth extraction with the geometric localization
required by Lemma2.1: one closed containing ball excludes the pole. -/
theorem exists_compact_growth_localization [SecondCountableTopology X]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.InnerRegular]
    (t : ℝ≥0) (ht : (t : ℝ≥0∞) < upperHausdorffDim μ)
    (S : Set X) (hS : MeasurableSet S) (hfull : μ Sᶜ = 0)
    (p : X) (hp : p ∉ S) :
    ∃ (F : Set X) (c : X) (r R : ℝ), IsCompact F ∧ F ⊆ S ∧ μ F ≠ 0 ∧
      F ⊆ closedBall c r ∧ p ∉ closedBall c r ∧ 0 < r ∧ 0 < R ∧
      ∀ x ∈ F, ∀ a : ℝ, 0 < a → a < R →
        μ (ball x a) ≤ (ENNReal.ofReal a) ^ (t : ℝ) := by
  obtain ⟨K, hK, hKS, hmass, R, hR, hgrowth⟩ :=
    exists_positive_compact_uniform_growth_set_of_full μ t ht S hS hfull
  obtain ⟨F, c, r, hF, hFK, hFmass, hball, hpball, hr⟩ :=
    exists_positive_compact_in_ball_avoiding μ hK hmass p (fun h => hp (hKS h))
  exact ⟨F, c, r, R, hF, hFK.trans hKS, hFmass, hball, hpball, hr, hR,
    fun x hx a ha haR => hgrowth x (hFK hx) a ha haR⟩


/-- Integer reciprocal radius as stated in the reduction proof. -/
theorem exists_compact_growth_localization_integer [SecondCountableTopology X]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.InnerRegular]
    (t : ℝ≥0) (ht : (t : ℝ≥0∞) < upperHausdorffDim μ)
    (S : Set X) (hS : MeasurableSet S) (hfull : μ Sᶜ = 0)
    (p : X) (hp : p ∉ S) :
    ∃ (F : Set X) (c : X) (r : ℝ) (j : ℕ), IsCompact F ∧ F ⊆ S ∧ μ F ≠ 0 ∧
      F ⊆ closedBall c r ∧ p ∉ closedBall c r ∧ 0 < r ∧ 0 < j ∧
      ∀ x ∈ F, ∀ a : ℝ, 0 < a → a < 1 / (j : ℝ) →
        μ (ball x a) ≤ (ENNReal.ofReal a) ^ (t : ℝ) := by
  obtain ⟨F, c, r, R, hF, hFS, hmass, hball, hpball, hr, hR, hgrowth⟩ :=
    exists_compact_growth_localization μ t ht S hS hfull p hp
  obtain ⟨j, hj⟩ := (smallRadius_tendsto_zero.eventually (gt_mem_nhds hR)).exists
  refine ⟨F, c, r, j+1, hF, hFS, hmass, hball, hpball, hr, Nat.succ_pos _, ?_⟩
  intro x hx a ha haj
  apply hgrowth x hx a ha
  apply lt_trans _ hj
  simpa only [smallRadius, Nat.cast_add, Nat.cast_one] using haj

/-- Every measure dominating the localized positive restriction has at least
the requested dimension. Brownian first-hit domination can be applied here. -/
theorem exists_compact_localization_dimension_transfer [SecondCountableTopology X]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.InnerRegular]
    (t : ℝ≥0) (ht0 : 0 < (t : ℝ))
    (ht : (t : ℝ≥0∞) < upperHausdorffDim μ)
    (S : Set X) (hS : MeasurableSet S) (hfull : μ Sᶜ = 0)
    (p : X) (hp : p ∉ S) :
    ∃ (F : Set X) (c : X) (r : ℝ), IsCompact F ∧ F ⊆ S ∧ μ F ≠ 0 ∧
      F ⊆ closedBall c r ∧ p ∉ closedBall c r ∧ 0 < r ∧
      ∀ ν : Measure X, μ.restrict F ≪ ν → (t : ℝ≥0∞) ≤ upperHausdorffDim ν := by
  obtain ⟨F, c, r, R, hF, hFS, hmass, hball, hpball, hr, hR, hgrowth⟩ :=
    exists_compact_growth_localization μ t ht S hS hfull p hp
  refine ⟨F, c, r, hF, hFS, hmass, hball, hpball, hr, ?_⟩
  intro ν hac
  exact le_upperHausdorffDim_of_growth_and_ac μ ν F hF.isClosed.measurableSet
    ht0 hR hmass hgrowth hac

end HarmonicMeasure

