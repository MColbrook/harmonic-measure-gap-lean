module

public import MarkovProcess.Examples.BrownianMotionEuclidean
public import MarkovProcess.Trajectory.ExitLaw

/-!
# Actual Brownian exit measures

The definitions use Scott Armstrong's Apache-2.0 MarkovProcess library at
commit 2486404169c10c774164626503aba4ed7c1f0da5. Its continuous-path process
is proved to have Gaussian marginals, independent increments and continuous
paths; its exit law restricts to finite exits before mapping to the exit point.
Thus unbounded domains retain their possible subprobability mass.

The pathwise comparison below is part of the proof of the paper's Lemma 2.1:
an exit into a closed subset of the boundary is also the first hit of that set.
The capacity/equilibrium and absolute-continuity arguments are separate work.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory MarkovProcess
open scoped ENNReal NNReal

namespace HarmonicMeasure.Analytic

abbrev Euclidean (d : ℕ) := EuclideanSpace ℝ (Fin d)

instance euclideanMeasurableSpace (d : ℕ) : MeasurableSpace (Euclidean d) :=
  inferInstance

instance euclideanBorelSpace (d : ℕ) : BorelSpace (Euclidean d) := by
  infer_instance

abbrev Path (d : ℕ) := MarkovProcess.ContinuousPath (Euclidean d)

/-- Brownian probability law started at the actual point `x`. -/
def brownianLaw (d : ℕ) (x : Euclidean d) : Measure (Path d) :=
  MarkovProcess.brownianMotionE x

instance brownianLaw_isProbability (d : ℕ) (x : Euclidean d) :
    IsProbabilityMeasure (brownianLaw d x) := by
  unfold brownianLaw
  infer_instance

/-- The process has the Brownian properties, after recentering at its pole. -/
theorem brownianLaw_isBrownian (d : ℕ) (x : Euclidean d) :
    MarkovProcess.IsBrownianE (fun t (ω : Path d) => ω t - x) (brownianLaw d x) :=
  MarkovProcess.isBrownianE_brownianMotionE x

/-- The actual position at the first exit, with an irrelevant zero-time
extension on paths whose exit time is infinite. -/
def exitLocation {X : Type*} [PseudoMetricSpace X] (U : Set X)
    (ω : MarkovProcess.ContinuousPath X) : X :=
  ω ((MarkovProcess.ContinuousPath.exitTime U ω).toNNReal)

/-- Harmonic measure with pole `x`: the Brownian exit law on finite exits. -/
def harmonicMeasure {d : ℕ} (U : Set (Euclidean d)) (hU : IsOpen U)
    (x : Euclidean d) : Measure (Euclidean d) :=
  MarkovProcess.SubMarkovKernelSemigroup.IsConservative.exitLaw
    (P := MarkovProcess.heatSemigroupE) MarkovProcess.isConservative_heatSemigroupE U hU x

/-- This is exactly the event formula in the paper, without normalizing the law. -/
theorem harmonicMeasure_apply {d : ℕ} (U : Set (Euclidean d)) (hU : IsOpen U)
    (x : Euclidean d) {A : Set (Euclidean d)} (hA : MeasurableSet A) :
    harmonicMeasure U hU x A = brownianLaw d x
      {ω | MarkovProcess.ContinuousPath.exitTime U ω < ⊤ ∧ exitLocation U ω ∈ A} := by
  simpa only [harmonicMeasure, brownianLaw, MarkovProcess.brownianMotionE, exitLocation,
    MarkovProcess.ContinuousPath.exitTimeTop, MarkovProcess.ContinuousPath.untopD_exitTime] using
    (MarkovProcess.SubMarkovKernelSemigroup.IsConservative.exitLaw_apply
      (P := MarkovProcess.heatSemigroupE) MarkovProcess.isConservative_heatSemigroupE U hU x hA)

theorem harmonicMeasure_univ {d : ℕ} (U : Set (Euclidean d)) (hU : IsOpen U)
    (x : Euclidean d) :
    harmonicMeasure U hU x univ = brownianLaw d x
      {ω | MarkovProcess.ContinuousPath.exitTime U ω < ⊤} := by
  rw [harmonicMeasure_apply U hU x MeasurableSet.univ]
  simp only [mem_univ, and_true]

theorem harmonicMeasure_mass_le_one {d : ℕ} (U : Set (Euclidean d)) (hU : IsOpen U)
    (x : Euclidean d) : harmonicMeasure U hU x univ ≤ 1 := by
  rw [harmonicMeasure_univ]
  exact (measure_mono (subset_univ _)).trans_eq (measure_univ (μ := brownianLaw d x))

instance harmonicMeasure_isFinite {d : ℕ} (U : Set (Euclidean d)) (hU : IsOpen U)
    (x : Euclidean d) : IsFiniteMeasure (harmonicMeasure U hU x) :=
  ⟨(harmonicMeasure_mass_le_one U hU x).trans_lt (by simp)⟩

theorem harmonicMeasure_carried_by_frontier {d : ℕ} (U : Set (Euclidean d))
    (hU : IsOpen U) {x : Euclidean d} (hx : x ∈ U) :
    harmonicMeasure U hU x (frontier U)ᶜ = 0 := by
  exact MarkovProcess.SubMarkovKernelSemigroup.IsConservative.exitLaw_apply_compl_frontier
    (P := MarkovProcess.heatSemigroupE) MarkovProcess.isConservative_heatSemigroupE U hU
    MarkovProcess.kolmogorovRegular_heatSemigroupE hx

section PathComparison

variable {X : Type*} [PseudoMetricSpace X]

/-- Enlarging a set can only postpone its first exit. -/
theorem exitTime_mono {U V : Set X} (hUV : U ⊆ V)
    (ω : MarkovProcess.ContinuousPath X) :
    MarkovProcess.ContinuousPath.exitTime U ω ≤ MarkovProcess.ContinuousPath.exitTime V ω := by
  unfold MarkovProcess.ContinuousPath.exitTime
  apply sInf_le_sInf
  rintro t ⟨u, rfl, hu⟩
  exact ⟨u, rfl, fun h => hu (hUV h)⟩

/-- If the exit from the smaller set already lies outside the larger one,
both first exits coincide. -/
theorem exitTime_eq_of_exitLocation_not_mem {U V : Set X} (hUV : U ⊆ V)
    (ω : MarkovProcess.ContinuousPath X)
    (hfin : MarkovProcess.ContinuousPath.exitTime U ω < ⊤)
    (hout : exitLocation U ω ∉ V) :
    MarkovProcess.ContinuousPath.exitTime U ω = MarkovProcess.ContinuousPath.exitTime V ω := by
  apply le_antisymm (exitTime_mono hUV ω)
  have hle := MarkovProcess.ContinuousPath.exitTime_le_of_notMem V ω
    ((MarkovProcess.ContinuousPath.exitTime U ω).toNNReal) hout
  simpa only [ENNReal.coe_toNNReal hfin.ne] using hle

end PathComparison

/-- The first-hit law of a closed set outside the domain dominates the exit
law restricted to that set. This is the pathwise domination used in Lemma 2.1. -/
theorem harmonicMeasure_restrict_le_hit {d : ℕ} (U F : Set (Euclidean d))
    (hU : IsOpen U) (hF : IsClosed F) (hFU : F ⊆ Uᶜ) (x : Euclidean d) :
    (harmonicMeasure U hU x).restrict F ≤ harmonicMeasure Fᶜ hF.isOpen_compl x := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.restrict_apply hA, harmonicMeasure_apply U hU x (hA.inter hF.measurableSet),
    harmonicMeasure_apply Fᶜ hF.isOpen_compl x hA]
  apply measure_mono
  rintro ω ⟨hfin, hAω, hFω⟩
  have hUV : U ⊆ Fᶜ := fun y hy hyF => hFU hyF hy
  have hout : exitLocation U ω ∉ Fᶜ := fun h => h hFω
  have heq := exitTime_eq_of_exitLocation_not_mem hUV ω hfin hout
  constructor
  · simpa only [← heq] using hfin
  · simpa only [exitLocation, ← heq] using hAω


end HarmonicMeasure.Analytic
