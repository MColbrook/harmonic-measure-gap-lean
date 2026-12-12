module

public import HarmonicMeasureAnalytic.DimensionSupremum
public import HarmonicMeasureAnalytic.GaussianPositivity
public import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section


/-! A genuine nonzero exit-law witness and the literal real-supremum formula for D_d. -/

noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal NNReal

namespace HarmonicMeasure.Analytic

/-- A bounded proper domain in every positive Euclidean dimension. -/
def unitBallDomain (d : ℕ) (hd : 0 < d) : ProperDomain d where
  carrier := Metric.ball (0 : Euclidean d) 1
  isOpen := Metric.isOpen_ball
  isConnected := (convex_ball (0 : Euclidean d) 1).isConnected
    ⟨0, Metric.mem_ball_self zero_lt_one⟩
  proper := by
    letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    obtain ⟨y, hy⟩ := NormedSpace.exists_lt_norm ℝ (Euclidean d) 1
    intro heq
    have hmem : y ∈ Metric.ball (0 : Euclidean d) 1 := by rw [heq]; trivial
    have hnorm : ‖y‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hmem
    exact (not_lt_of_ge hy.le) hnorm

theorem zero_mem_unitBallDomain (d : ℕ) (hd : 0 < d) :
    (0 : Euclidean d) ∈ (unitBallDomain d hd).carrier :=
  Metric.mem_ball_self zero_lt_one

theorem unitBallDomain_exterior_nonempty (d : ℕ) (hd : 0 < d) :
    (interior (unitBallDomain d hd).carrierᶜ).Nonempty := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨y, hy⟩ := NormedSpace.exists_lt_norm ℝ (Euclidean d) 1
  have ho : IsOpen {z : Euclidean d | 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hsub : {z : Euclidean d | 1 < ‖z‖} ⊆ (unitBallDomain d hd).carrierᶜ := by
    intro z hz hmem
    have hnorm : ‖z‖ < 1 := by
      simpa only [unitBallDomain, Metric.mem_ball, dist_zero_right] using hmem
    exact (not_lt_of_ge hz.le) hnorm
  exact ⟨y, mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (ho.mem_nhds hy) hsub)⟩

theorem unitBallDomain_exit_ne_zero (d : ℕ) (hd : 0 < d) :
    harmonicMeasure (unitBallDomain d hd).carrier (unitBallDomain d hd).isOpen 0 ≠ 0 :=
  harmonicMeasure_ne_zero_of_exterior _ _ _ (unitBallDomain_exterior_nonempty d hd)

/-- The literal set of real measure dimensions appearing in the paper. -/
def harmonicDimensionValues (d : ℕ) : Set ℝ :=
  {a | ∃ (U : ProperDomain d) (x : Euclidean d), x ∈ U.carrier ∧
    harmonicMeasure U.carrier U.isOpen x ≠ 0 ∧
    (upperHausdorffDim (harmonicMeasure U.carrier U.isOpen x)).toReal = a}

theorem harmonicDimensionValues_nonempty {d : ℕ} (hd : 0 < d) :
    (harmonicDimensionValues d).Nonempty :=
  ⟨_, unitBallDomain d hd, 0, zero_mem_unitBallDomain d hd, unitBallDomain_exit_ne_zero d hd, rfl⟩

theorem harmonicDimensionValues_bddAbove (d : ℕ) : BddAbove (harmonicDimensionValues d) := by
  refine ⟨(d : ℝ), ?_⟩
  rintro a ⟨U, x, _hx, _hμ, rfl⟩
  exact upperHausdorffDim_euclidean_toReal_le d _

/-- In the paper's dimensions, the extended-real construction equals exactly
the supremum in R over all eligible harmonic measures. -/
theorem dimensionSup_eq_sSup {d : ℕ} (hd : 0 < d) :
    dimensionSup d = sSup (harmonicDimensionValues d) := by
  have hn := harmonicDimensionValues_nonempty hd
  have hb := harmonicDimensionValues_bddAbove d
  have hnonnegative : 0 ≤ sSup (harmonicDimensionValues d) := by
    obtain ⟨a, ha⟩ := hn
    have ha0 : 0 ≤ a := by
      rcases ha with ⟨U, x, _hx, _hμ, rfl⟩
      exact ENNReal.toReal_nonneg
    exact ha0.trans (le_csSup hb ha)
  apply le_antisymm
  · apply dimensionSup_le_of_forall hnonnegative
    intro U x hx hμ
    exact le_csSup hb ⟨U, x, hx, hμ, rfl⟩
  · apply csSup_le hn
    rintro a ⟨U, x, hx, hμ, rfl⟩
    exact harmonic_dimension_le_sup U x hx hμ


end HarmonicMeasure.Analytic
