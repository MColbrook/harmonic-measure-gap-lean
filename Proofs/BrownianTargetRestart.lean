module

public import BrownianNestedExit

@[expose] public section


/-! Genuine stopping at an unbounded localization domain. A landing target
outside the localization forces a finite localization exit on every path
that contributes to that hit, so no finite-exit premise is introduced.
The resulting boundary comparison is proved from actual strong Markov
stopping, including the possible infinite stopping time.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction
open scoped Topology ENNReal NNReal Classical

namespace HarmonicMeasure.Heat
open MarkovProcess.ContinuousPath

theorem brownianExitLaw_eq_restart_of_target_inside (d : ℕ)
    (U V : Set (Ambient d)) (hU : IsOpen U) (hV : IsOpen V) (hsub : V⊆U)
    (A : Set (Ambient d)) (hA : MeasurableSet A) (hAV : A⊆Vᶜ) (x : Ambient d) :
    brownianExitLaw d U hU x A =
      ∫⁻ y,brownianExitLaw d U hU y A ∂brownianExitLaw d V hV x := by
  rw [brownianExitLaw_apply_hitEvent d U hU x A hA]
  have hM := measurableSet_brownianHitEvent d U hU A hA
  have he : brownianHitEvent d U A =
      {omega | exitTime V omega<⊤ ∧
        shift ((exitTime V omega).toNNReal) omega∈brownianHitEvent d U A} := by
    ext omega
    constructor
    · intro h
      have hcoord : omega (exitTime U omega).toNNReal∈A := by
        simpa only [untopD_exitTimeTop_eq_toNNReal U omega h.1.ne] using h.2
      have hle : exitTime V omega≤exitTime U omega := by
        have hv := exitTime_le_of_notMem V omega (exitTime U omega).toNNReal (hAV hcoord)
        simpa only [ENNReal.coe_toNNReal h.1.ne] using hv
      have hvf := hle.trans_lt h.1
      refine ⟨hvf,?_⟩
      apply (brownianHitEvent_shift_iff_of_le d U A omega _ ?_).mpr h
      simpa only [ENNReal.coe_toNNReal hvf.ne] using hle
    · intro h
      apply (brownianHitEvent_shift_iff_of_le d U A omega _ ?_).mp h.2
      rw [ENNReal.coe_toNNReal h.1.ne]
      exact exitTime_mono_set d hsub omega
  rw [he,brownian_restarted_path_event_eq d V hV x _ hM]
  apply lintegral_congr
  intro y
  exact (brownianExitLaw_apply_hitEvent d U hU y A hA).symm

theorem brownianExitLaw_boundary_comparison (d : ℕ)
    (U V : Set (Ambient d)) (hU : IsOpen U) (hV : IsOpen V) (hsub : V⊆U)
    (A B : Set (Ambient d)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAV : A⊆Vᶜ) (hBV : B⊆Vᶜ) (C : ℝ≥0∞)
    (hBound : ∀ y∈frontier V,brownianExitLaw d U hU y A≤C*brownianExitLaw d U hU y B)
    (x : Ambient d) (hx : x∈V) :
    brownianExitLaw d U hU x A≤C*brownianExitLaw d U hU x B := by
  rw [brownianExitLaw_eq_restart_of_target_inside d U V hU hV hsub A hA hAV x,
    brownianExitLaw_eq_restart_of_target_inside d U V hU hV hsub B hB hBV x]
  have hm : Measurable (fun y => brownianExitLaw d U hU y B) :=
    (MarkovProcess.SubMarkovKernelSemigroup.IsConservative.exitLaw
      MarkovProcess.isConservative_heatSemigroupE U hU).measurable_coe hB
  calc
    _ ≤ ∫⁻ y,C*brownianExitLaw d U hU y B ∂brownianExitLaw d V hV x := by
      apply lintegral_mono_ae
      filter_upwards [show ∀ᵐ y ∂brownianExitLaw d V hV x,y∈frontier V from ae_iff.mpr
        (brownianExitLaw_compl_frontier d V hV hx)] with y hy
      exact hBound y hy
    _ = _ := lintegral_const_mul C hm

end HarmonicMeasure.Heat
