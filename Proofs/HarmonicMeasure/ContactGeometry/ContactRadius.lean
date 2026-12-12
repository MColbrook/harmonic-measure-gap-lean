module

public import HarmonicMeasure.ContactGeometry.ContactInjectivity
public import HarmonicMeasure.ContactGeometry.InitialTangentBall
public import HarmonicMeasure.Maximum.MaximumRegularity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

@[expose] public section


/-! Measurability of genuine contact sets and the actual extended maximal
contact radius. A rational supremum is proved equal to the supremum of all
actual positive contact radii; no endpoint or measurable selector is assumed.
-/
noncomputable section
open MeasureTheory Set Filter
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace ENNReal

namespace HarmonicMeasure.Contact

theorem normalMap_measurable (d : ℕ) (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) :
    Measurable (normalMap d v) := by
  have hg := (smooth_gradient d v hv).continuous.measurable
  unfold normalMap unitGradient
  fun_prop

theorem contactMap_measurable (d : ℕ) (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) (r : ℝ) :
    Measurable (contactMap d v r) := by
  have hn := normalMap_measurable d v hv
  unfold contactMap
  fun_prop

theorem mem_contactRadii_iff_ballMaximum (d : ℕ) (v : Ambient d → ℝ)
    (hv : Continuous v) (x : Ambient d) (r : ℝ) (hr : 0 < r) :
    r ∈ contactRadii d v x ↔ ballMaximum d v r (contactMap d v r x) = v x := by
  constructor
  · intro hm
    exact ballMaximum_eq_of_isMaxOn d v r _ x hm.2.1 hm.2.2
  · intro heq
    refine ⟨hr, point_in_tangent_ball d x _ (unitGradient_norm_le_one _) r hr.le, ?_⟩
    intro z hz
    exact (le_ballMaximum d v hv r hr.le _ z hz).trans_eq heq

theorem contactRadii_slice_measurable (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (r : ℝ) : MeasurableSet {x | r ∈ contactRadii d v x} := by
  by_cases hr : 0 < r
  · have hset : {x | r ∈ contactRadii d v x} =
        {x | ballMaximum d v r (contactMap d v r x) = v x} := by
      ext x
      exact mem_contactRadii_iff_ballMaximum d v hv.continuous x r hr
    rw [hset]
    exact measurableSet_eq_fun
      ((ballMaximum_center_continuous d v hv r hr).measurable.comp (contactMap_measurable d v hv r))
      hv.continuous.measurable
  · have hset : {x | r ∈ contactRadii d v x} = ∅ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hx
      exact hr hx.1
    rw [hset]
    exact MeasurableSet.empty

def maximalContactRadius (d : ℕ) (v : Ambient d → ℝ) (x : Ambient d) : ENNReal := by
  classical
  exact ⨆ q : ℚ, if (q : ℝ) ∈ contactRadii d v x then ENNReal.ofReal (q : ℝ) else 0

theorem contactRadius_le_maximal (d : ℕ) (v : Ambient d → ℝ) (x : Ambient d)
    (r : ℝ) (hr : r ∈ contactRadii d v x) : ENNReal.ofReal r ≤ maximalContactRadius d v x := by
  classical
  by_cases htop : maximalContactRadius d v x = ⊤
  · simp [htop]
  have hle : r ≤ (maximalContactRadius d v x).toReal := by
    by_contra hn
    have hlt : (maximalContactRadius d v x).toReal < r := lt_of_not_ge hn
    obtain ⟨q, hqL, hqR⟩ := exists_rat_btwn hlt
    have hq0 : 0 < (q : ℝ) := (ENNReal.toReal_nonneg).trans_lt hqL
    have hqC := contactRadii_downward_closed d v x hr hq0 hqR.le
    have hqBound : ENNReal.ofReal (q : ℝ) ≤ maximalContactRadius d v x := by
      unfold maximalContactRadius
      exact le_iSup_of_le q (by rw [if_pos hqC])
    have hqReal := ENNReal.toReal_mono htop hqBound
    rw [ENNReal.toReal_ofReal hq0.le] at hqReal
    linarith
  calc
    ENNReal.ofReal r ≤ ENNReal.ofReal (maximalContactRadius d v x).toReal := ENNReal.ofReal_le_ofReal hle
    _ = maximalContactRadius d v x := ENNReal.ofReal_toReal htop

theorem maximalContactRadius_eq_sSup (d : ℕ) (v : Ambient d → ℝ) (x : Ambient d) :
    maximalContactRadius d v x = sSup (ENNReal.ofReal '' contactRadii d v x) := by
  classical
  apply le_antisymm
  · unfold maximalContactRadius
    apply iSup_le
    intro q
    by_cases hq : (q : ℝ) ∈ contactRadii d v x
    · rw [if_pos hq]
      exact le_sSup ⟨(q : ℝ), hq, rfl⟩
    · simp [hq]
  · apply sSup_le
    rintro z ⟨r, hr, rfl⟩
    exact contactRadius_le_maximal d v x r hr

theorem maximalContactRadius_measurable (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) : Measurable (maximalContactRadius d v) := by
  classical
  unfold maximalContactRadius
  apply Measurable.iSup
  intro q
  exact Measurable.ite (contactRadii_slice_measurable d v hv (q : ℝ)) measurable_const measurable_const

theorem maximalContactRadius_pos (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (x : Ambient d) (hg : gradient v x ≠ 0) :
    0 < maximalContactRadius d v x := by
  obtain ⟨r, hr⟩ := contactRadii_nonempty d v hv x hg
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hr.1) (contactRadius_le_maximal d v x r hr)

end HarmonicMeasure.Contact

