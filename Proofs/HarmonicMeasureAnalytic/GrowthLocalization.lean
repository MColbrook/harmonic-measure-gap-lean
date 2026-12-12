module

public import HarmonicMeasureAnalytic.Brownian
public import HarmonicMeasure.MeasureLocalization

@[expose] public section


/-!
# First-hit dimension localization for actual Brownian exit laws

This composes the proved positive compact growth extraction with the genuine
Brownian pathwise domination. It proves the initial localization step of paper
Lemma2.1, with no bounded-domain surrogate and with subprobability exit mass
retained. Brownian/equilibrium identification and nonpolarity are not asserted.
The imported Brownian interface attributes the reused MarkovProcess library.
-/

noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Analytic

/-- Genuine Brownian first-hit localization from the initial part of Lemma2.1.
The equilibrium identification and nonpolarity conclusion are separate. -/
theorem exists_compact_firstHit_dimension_localization {d : ℕ}
    (U : Set (Euclidean d)) (hU : IsOpen U) (x : Euclidean d) (hx : x ∈ U)
    (t : ℝ≥0) (ht0 : 0 < (t : ℝ))
    (ht : (t : ℝ≥0∞) < upperHausdorffDim (harmonicMeasure U hU x)) :
    ∃ (F : Set (Euclidean d)) (c : Euclidean d) (r : ℝ),
      IsCompact F ∧ F ⊆ frontier U ∧ harmonicMeasure U hU x F ≠ 0 ∧
      F ⊆ closedBall c r ∧ x ∉ closedBall c r ∧ 0 < r ∧
      ∃ hF : IsClosed F,
        (harmonicMeasure U hU x).restrict F ≤ harmonicMeasure Fᶜ hF.isOpen_compl x ∧
        harmonicMeasure Fᶜ hF.isOpen_compl x ≠ 0 ∧
        (t : ℝ≥0∞) ≤ upperHausdorffDim (harmonicMeasure Fᶜ hF.isOpen_compl x) := by
  have hfr : frontier U ⊆ Uᶜ := by
    intro y hy hyU
    have hyint : y ∈ interior U := by simpa only [hU.interior_eq] using hyU
    exact hy.2 hyint
  have hxfr : x ∉ frontier U := fun h => hfr h hx
  obtain ⟨F, c, r, hF, hFfr, hmass, hball, hxball, hr, htransfer⟩ :=
    HarmonicMeasure.exists_compact_localization_dimension_transfer
      (harmonicMeasure U hU x) t ht0 ht (frontier U)
      isClosed_frontier.measurableSet (harmonicMeasure_carried_by_frontier U hU hx) x hxfr
  have hdom := harmonicMeasure_restrict_le_hit U F hU hF.isClosed (hFfr.trans hfr) x
  have hne : harmonicMeasure Fᶜ hF.isClosed.isOpen_compl x ≠ 0 := by
    intro hz
    have hrzero : (harmonicMeasure U hU x).restrict F = 0 :=
      le_antisymm (by simpa only [hz] using hdom) bot_le
    exact hmass (Measure.restrict_eq_zero.mp hrzero)
  exact ⟨F, c, r, hF, hFfr, hmass, hball, hxball, hr, hF.isClosed, hdom, hne,
    htransfer _ hdom.absolutelyContinuous⟩

end HarmonicMeasure.Analytic
