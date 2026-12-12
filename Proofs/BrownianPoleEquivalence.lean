module

public import BrownianHittingConnected
public import HarmonicMeasure.MeasureDimension

@[expose] public section


/-! Literal pole-independence assertion of the manuscript. Genuine Brownian
exit probabilities have already proved zero propagation on preconnected sets.
Measurable null hulls extend the resulting statement from Borel test sets to
all null sets; finite exit laws turn zero real mass back into zero measure.
Reuses Mathlib measure-null-hull, ENNReal and absolute-continuity APIs
(Mathlib contributors, Apache-2.0) and this project's proved Harnack propagation. -/
noncomputable section
open Set Filter MeasureTheory Metric
open HarmonicMeasure.Reduction
namespace HarmonicMeasure.Heat
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

theorem brownianExitLaw_ac_of_preconnected (d : ℕ) (hd : 3 ≤ d)
    (U : Set (Ambient d)) (hU : IsOpen U) (hConn : IsPreconnected U)
    (x y : Ambient d) (hx : x ∈ U) (hy : y ∈ U) :
    brownianExitLaw d U hU y ≪ brownianExitLaw d U hU x := by
  intro A hA
  let B := toMeasurable (brownianExitLaw d U hU x) A
  have hB : MeasurableSet B := measurableSet_toMeasurable _ _
  have hBx : brownianExitLaw d U hU x B = 0 := by
    change brownianExitLaw d U hU x (toMeasurable (brownianExitLaw d U hU x) A) = 0
    rwa [measure_toMeasurable]
  have hpx : hittingProbability d U hU B x = 0 := by
    simp only [hittingProbability,hBx,ENNReal.toReal_zero]
  have hpy := hittingProbability_zero_on_preconnected d hd U hU B hB U hConn
    (Subset.refl _) x hx hpx y hy
  have hBy : brownianExitLaw d U hU y B = 0 := by
    change (brownianExitLaw d U hU y B).toReal = 0 at hpy
    by_contra hn
    have hp : 0 < (brownianExitLaw d U hU y B).toReal :=
      ENNReal.toReal_pos hn (measure_ne_top _ _)
    exact (ne_of_gt hp) hpy
  exact measure_mono_null (subset_toMeasurable _ _) hBy

theorem brownianExitLaw_mutually_ac_of_preconnected (d : ℕ) (hd : 3 ≤ d)
    (U : Set (Ambient d)) (hU : IsOpen U) (hConn : IsPreconnected U)
    (x y : Ambient d) (hx : x ∈ U) (hy : y ∈ U) :
    (brownianExitLaw d U hU x ≪ brownianExitLaw d U hU y) ∧
      (brownianExitLaw d U hU y ≪ brownianExitLaw d U hU x) :=
  ⟨brownianExitLaw_ac_of_preconnected d hd U hU hConn y x hy hx,
    brownianExitLaw_ac_of_preconnected d hd U hU hConn x y hx hy⟩

theorem brownianExitLaw_same_null_sets_of_preconnected (d : ℕ) (hd : 3 ≤ d)
    (U : Set (Ambient d)) (hU : IsOpen U) (hConn : IsPreconnected U)
    (x y : Ambient d) (hx : x ∈ U) (hy : y ∈ U) :
    ∀ A : Set (Ambient d), brownianExitLaw d U hU x A = 0 ↔ brownianExitLaw d U hU y A = 0 := by
  have h := brownianExitLaw_mutually_ac_of_preconnected d hd U hU hConn x y hx hy
  intro A
  exact ⟨fun hz => h.2 hz,fun hz => h.1 hz⟩

theorem brownianExitLaw_dimension_eq_of_preconnected (d : ℕ) (hd : 3 ≤ d)
    (U : Set (Ambient d)) (hU : IsOpen U) (hConn : IsPreconnected U)
    (x y : Ambient d) (hx : x ∈ U) (hy : y ∈ U) :
    upperHausdorffDim (brownianExitLaw d U hU x) = upperHausdorffDim (brownianExitLaw d U hU y) := by
  have h := brownianExitLaw_mutually_ac_of_preconnected d hd U hU hConn x y hx hy
  exact upperHausdorffDim_eq_of_mutual_ac h.1 h.2

end HarmonicMeasure.Heat
