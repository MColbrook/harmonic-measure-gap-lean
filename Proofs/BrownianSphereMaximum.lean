module

public import BrownianTargetRestart

@[expose] public section


/-! Actual exterior maximum bound for a Borel landing event inside a
closed ball. Stopping at the first entrance to that ball gives the result
directly, including paths that never enter; no PDE maximum principle or
finite stopping-time assumption is supplied.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction
open scoped Topology ENNReal NNReal Classical

namespace HarmonicMeasure.Heat

theorem brownianExitLaw_le_sphere_bound (d : ℕ)
    (U : Set (Ambient d)) (hU : IsOpen U) (A : Set (Ambient d)) (hA : MeasurableSet A)
    (c : Ambient d) (r : ℝ) (hAin : A⊆closedBall c r) (M : ℝ≥0∞)
    (hM : ∀ y∈sphere c r,brownianExitLaw d U hU y A≤M)
    (x : Ambient d) (hx : x∉closedBall c r) :
    brownianExitLaw d U hU x A≤M := by
  let V := (closedBall c r)ᶜ
  have hV : IsOpen V := isClosed_closedBall.isOpen_compl
  have hh := brownianExitLaw_le_restart_of_target_inside d U V hU hV A hA
    (fun z hz => by simpa only [V,mem_compl_iff,not_not] using hAin hz) x
  apply hh.trans
  calc
    _ ≤ ∫⁻ _y,M ∂brownianExitLaw d V hV x := by
      apply lintegral_mono_ae
      filter_upwards [show ∀ᵐ y ∂brownianExitLaw d V hV x,y∈frontier V from ae_iff.mpr
        (brownianExitLaw_compl_frontier d V hV hx)] with y hy
      have hs : y∈sphere c r := frontier_closedBall_subset_sphere (by
        simpa only [V,frontier_compl] using hy)
      exact hM y hs
    _ = M*brownianExitLaw d V hV x univ := lintegral_const M
    _ ≤ M*1 := mul_le_mul' le_rfl (brownianExitLaw_mass_le_one d V hV x)
    _ = M := mul_one _

end HarmonicMeasure.Heat
