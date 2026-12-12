module

public import PalomarBrownianValue

@[expose] public section

set_option backward.proofsInPublic true


/-! These ordinary definitions mirror the Mathlib-only Challenge exactly.
The exit measure is the actual continuous-path first-exit distribution,
restricted to finite exit before pushforward. It need not have total mass one.
-/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace PalomarHarmonic

def pathLaw (d : ℕ) (x : E d) : Measure (Path d) := (brownian d).val x
def pathMixture (d : ℕ) (μ : Measure (E d)) : Measure (Path d) := μ.bind (brownian d).val
def firstExit (d : ℕ) (U : Set (E d)) (path : Path d) : ENNReal :=
  sInf {s | ∃ t : NNReal,s=(t : ENNReal) ∧ path t∉U}
def exitLocation (d : ℕ) (U : Set (E d)) (path : Path d) : E d :=
  path ((firstExit d U path).toNNReal)
def exitLaw (d : ℕ) (U : Set (E d)) (x : E d) : Measure (E d) :=
  (pathLaw d x).restrict {path | firstExit d U path<⊤} |>.map (exitLocation d U)
@[simp] theorem pathLaw_eq_native (d : ℕ) (x : E d) :
    pathLaw d x = MarkovProcess.brownianMotionE x := rfl

@[simp] theorem firstExit_eq_native (d : ℕ) (U : Set (E d)) (path : Path d) :
    firstExit d U path = MarkovProcess.ContinuousPath.exitTime U path := rfl

@[simp] theorem exitLocation_eq_native (d : ℕ) (U : Set (E d)) (path : Path d) :
    exitLocation d U path = HarmonicMeasure.Analytic.exitLocation U path := rfl

theorem measurable_exitLocation (d : ℕ) (U : Set (E d)) (hU : IsOpen U) :
    Measurable (exitLocation d U) := by
  change Measurable (fun path : MarkovProcess.ContinuousPath (E d) =>
    path ((MarkovProcess.ContinuousPath.exitTimeTop U path).untopD 0))
  exact MarkovProcess.ContinuousPath.measurable_eval_untopD_exitTimeTop U hU

theorem exitLaw_eq_harmonicMeasure (d : ℕ) (U : Set (E d))
    (hU : IsOpen U) (x : E d) :
    exitLaw d U x = HarmonicMeasure.Analytic.harmonicMeasure U hU x := by
  apply Measure.ext
  intro A hA
  rw [exitLaw, Measure.map_apply (measurable_exitLocation d U hU) hA,
    Measure.restrict_apply ((measurable_exitLocation d U hU) hA)]
  rw [HarmonicMeasure.Analytic.harmonicMeasure_apply U hU x hA]
  change MarkovProcess.brownianMotionE x
      ((exitLocation d U) ⁻¹' A ∩ {path | firstExit d U path < ⊤}) = _
  congr 1
  ext path
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
    firstExit_eq_native, exitLocation_eq_native]
  exact and_comm

theorem exitLaw_eq_brownianExitLaw (d : ℕ) (U : Set (E d))
    (hU : IsOpen U) (x : E d) :
    exitLaw d U x = HarmonicMeasure.Heat.brownianExitLaw d U hU x := by
  rw [exitLaw_eq_harmonicMeasure,
    HarmonicMeasure.Heat.native_harmonicMeasure_eq_brownianExitLaw]

end PalomarHarmonic
