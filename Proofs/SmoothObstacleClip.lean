module

public import SmoothPositivePartAdmissibility
public import EquilibriumFluxMeasure

@[expose] public section


/-!
# Genuine smooth obstacle-preserving clips

The positive-part approximants and their checked derivative formulas are
reused from the attributed MIT Akman port. Their difference at levels zero
and one preserves the literal smooth obstacle condition on every compact
set, including thin sets. The clip is flat at zero and so preserves actual
compact support. No closure property of a nonsmooth obstacle representative
is assumed.
-/

noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology ContDiff

namespace HarmonicMeasure.Potential
open BMCompactPDE

def smoothObstacleClip (j : ℕ) (t : ℝ) : ℝ :=
  smoothPositivePart j t - smoothPositivePart j (t - 1)

def smoothObstacleClipSlope (j : ℕ) (t : ℝ) : ℝ :=
  positivePartSlope j t - positivePartSlope j (t - 1)

theorem smoothPositivePart_nonneg (j : ℕ) (t : ℝ) : 0 ≤ smoothPositivePart j t := by
  by_cases ht : t ≤ 0
  · rw [smoothPositivePart_eq_zero_of_nonpos j ht]
  · exact mul_nonneg (lt_of_not_ge ht).le (Real.smoothTransition.nonneg _)

theorem smoothPositivePart_le_self_of_nonneg (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    smoothPositivePart j t ≤ t := by
  simpa only [Real.norm_of_nonneg (smoothPositivePart_nonneg j t), Real.norm_of_nonneg ht]
    using smoothPositivePart_norm_le j t

theorem self_sub_inv_le_smoothPositivePart (j : ℕ) (t : ℝ) :
    t - 1 / ((j : ℝ) + 1) ≤ smoothPositivePart j t := by
  have hJ : 0 < (j : ℝ) + 1 := by positivity
  by_cases ht : 1 ≤ ((j : ℝ) + 1) * t
  · rw [smoothPositivePart_eq_self_of_one_le j ht]
    exact sub_le_self _ (by positivity)
  · have hsmall : t < 1 / ((j : ℝ) + 1) :=
      (lt_div_iff₀ hJ).mpr (by nlinarith [lt_of_not_ge ht])
    linarith [smoothPositivePart_nonneg j t]

theorem smoothObstacleClip_contDiff (j : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothObstacleClip j) :=
  (smoothPositivePart_contDiff j).sub
    ((smoothPositivePart_contDiff j).comp (contDiff_id.sub contDiff_const))

theorem smoothObstacleClip_hasDerivAt (j : ℕ) (t : ℝ) :
    HasDerivAt (smoothObstacleClip j) (smoothObstacleClipSlope j t) t := by
  have hs : HasDerivAt (fun s : ℝ => smoothPositivePart j (s - 1))
      (positivePartSlope j (t - 1)) t := by
    simpa only [mul_one, Function.comp_def, id_eq] using
      (smoothPositivePart_hasDerivAt j (t - 1)).comp t ((hasDerivAt_id t).sub_const 1)
  exact (smoothPositivePart_hasDerivAt j t).sub hs

theorem smoothObstacleClip_zero (j : ℕ) : smoothObstacleClip j 0 = 0 := by
  simp only [smoothObstacleClip, smoothPositivePart_eq_zero_of_nonpos j (by norm_num : (0 : ℝ) ≤ 0),
    smoothPositivePart_eq_zero_of_nonpos j (by norm_num : (0 : ℝ) - 1 ≤ 0), sub_self]

theorem smoothObstacleClip_eq_zero_of_nonpos (j : ℕ) {t : ℝ} (ht : t ≤ 0) :
    smoothObstacleClip j t = 0 := by
  rw [smoothObstacleClip, smoothPositivePart_eq_zero_of_nonpos j ht,
    smoothPositivePart_eq_zero_of_nonpos j (by linarith)]
  norm_num

theorem one_le_smoothObstacleClip (j : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    1 ≤ smoothObstacleClip j t := by
  have hJ : 1 ≤ ((j : ℝ) + 1) * t := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (by linarith : 0 ≤ t)]
  rw [smoothObstacleClip, smoothPositivePart_eq_self_of_one_le j hJ]
  linarith [smoothPositivePart_le_self_of_nonneg j (by linarith : 0 ≤ t - 1)]

theorem smoothObstacleClip_bounds (j : ℕ) (t : ℝ) :
    0 ≤ smoothObstacleClip j t ∧ smoothObstacleClip j t ≤ 1 + 1 / ((j : ℝ) + 1) := by
  by_cases ht0 : t ≤ 0
  · rw [smoothObstacleClip_eq_zero_of_nonpos j ht0]
    exact ⟨le_rfl, by positivity⟩
  by_cases ht1 : t ≤ 1
  · have he : smoothObstacleClip j t = smoothPositivePart j t := by
      rw [smoothObstacleClip,
        smoothPositivePart_eq_zero_of_nonpos j (t := t - 1) (by linarith), sub_zero]
    rw [he]
    refine ⟨smoothPositivePart_nonneg j t, ?_⟩
    have h := smoothPositivePart_le_self_of_nonneg j (lt_of_not_ge ht0).le
    linarith [show (0 : ℝ) ≤ 1 / ((j : ℝ) + 1) by positivity]
  · have ht : 1 ≤ t := (lt_of_not_ge ht1).le
    refine ⟨zero_le_one.trans (one_le_smoothObstacleClip j ht), ?_⟩
    have hJ : 1 ≤ ((j : ℝ) + 1) * t := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (by linarith : 0 ≤ t)]
    rw [smoothObstacleClip, smoothPositivePart_eq_self_of_one_le j hJ]
    linarith [self_sub_inv_le_smoothPositivePart j (t - 1)]

theorem smoothObstacleClipSlope_eventually_eq (t : ℝ) :
    ∀ᶠ j : ℕ in atTop,
      smoothObstacleClipSlope j t = if 0 < t ∧ t ≤ 1 then 1 else 0 := by
  filter_upwards [positivePartSlope_eventually_eq t, positivePartSlope_eventually_eq (t - 1)]
    with j hj hk
  rw [smoothObstacleClipSlope, hj, hk]
  by_cases ht0 : 0 < t
  · by_cases ht1 : t ≤ 1
    · have hnot : ¬0 < t - 1 := by linarith
      simp only [if_pos ht0, if_neg hnot, if_pos (And.intro ht0 ht1), sub_zero]
    · have hpos : 0 < t - 1 := by linarith
      have hnot : ¬(0 < t ∧ t ≤ 1) := fun h => ht1 h.2
      simp only [if_pos ht0, if_pos hpos, if_neg hnot, sub_self]
  · have hnot : ¬0 < t - 1 := by linarith
    have hpair : ¬(0 < t ∧ t ≤ 1) := fun h => ht0 h.1
    simp only [if_neg ht0, if_neg hnot, if_neg hpair, sub_self]

theorem smoothObstacleClipSlope_uniform_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (j : ℕ) (t : ℝ), ‖smoothObstacleClipSlope j t‖ ≤ 2 * C := by
  obtain ⟨C, hC, hbound⟩ := positivePartSlope_uniform_bound
  refine ⟨C, hC, ?_⟩
  intro j t
  exact (norm_sub_le _ _).trans (by linarith [hbound j t, hbound j (t - 1)])

theorem gradient_smoothObstacleClip_comp {d : ℕ} {u : FluxSpace d → ℝ}
    (hu : Differentiable ℝ u) (j : ℕ) (x : FluxSpace d) :
    gradient (fun y => smoothObstacleClip j (u y)) x =
      smoothObstacleClipSlope j (u x) • gradient u x := by
  have hder := (smoothObstacleClip_hasDerivAt j (u x)).comp_hasFDerivAt x (hu x).hasFDerivAt
  unfold gradient
  change (InnerProductSpace.toDual ℝ (FluxSpace d)).symm
    (fderiv ℝ (smoothObstacleClip j ∘ u) x) = _
  rw [hder.fderiv]
  exact map_smul (InnerProductSpace.toDual ℝ (FluxSpace d)).symm _ _

/-- Every actual smooth competitor is clipped into an actual smooth competitor
with the exact same obstacle condition; no capacity-closure rule is assumed. -/
theorem admissible_smoothObstacleClip {d : ℕ} {K : Set (FluxSpace d)}
    {φ : FluxSpace d → ℝ} (hφ : BMCompactCapacityV2.Admissible K univ φ) (j : ℕ) :
    BMCompactCapacityV2.Admissible K univ (fun x => smoothObstacleClip j (φ x)) := by
  refine ⟨(smoothObstacleClip_contDiff j).comp hφ.1,
    hφ.2.1.comp_left (smoothObstacleClip_zero j), subset_univ _, ?_⟩
  intro x hx
  exact one_le_smoothObstacleClip j (hφ.2.2.2 x hx)

end HarmonicMeasure.Potential

