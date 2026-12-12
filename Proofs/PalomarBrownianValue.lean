module

public import PalomarBrownianContract
public import NativeSemanticBridge

@[expose] public section

set_option backward.proofsInPublic true


/-! The fully characterized Brownian selector is the actual continuous-path
MarkovProcess Brownian kernel (Scott Armstrong, Apache-2.0,
2486404169c10c774164626503aba4ed7c1f0da5). Its probability, initial
point, and joint Gaussian increments are proved by that construction.
No stopping, PDE, capacity, or dimension conclusion is a model field. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace PalomarHarmonic

abbrev brownian (d : ℕ) : BrownianKernelData d :=
  ⟨MarkovProcess.brownianMotionE (E := E d), by
    refine ⟨by infer_instance, ?_, ?_⟩
    · intro x
      exact MarkovProcess.SubMarkovKernelSemigroup.IsConservative.ae_eval_zero_eq
        MarkovProcess.isConservative_heatSemigroupE
        MarkovProcess.kolmogorovRegular_heatSemigroupE x
    · intro n t ht _ht0 x
      simpa only [gaussianIncrement, MarkovProcess.heatMeasure, zero_add] using
        (MarkovProcess.brownianMotionE_map_increments ht x)⟩

@[simp] theorem brownian_kernel (d : ℕ) :
    (brownian d).val = MarkovProcess.brownianMotionE (E := E d) := rfl

theorem brownian_isMarkov (d : ℕ) : IsMarkovKernel (brownian d).val :=
  (brownian d).property.1

theorem brownian_starts_at (d : ℕ) (x : E d) :
    ∀ᵐ path ∂(brownian d).val x, path 0 = x :=
  (brownian d).property.2.1 x

theorem brownian_joint_increments (d : ℕ) (n : ℕ)
    (t : Fin (n+1) → NNReal) (ht : Monotone t) (ht0 : t 0 = 0) (x : E d) :
    ((brownian d).val x).map
      (fun path (i : Fin n) => path (t i.succ) - path (t i.castSucc)) =
        Measure.pi (fun i : Fin n => gaussianIncrement d (t i.succ - t i.castSucc)) :=
  (brownian d).property.2.2 n t ht ht0 x

end PalomarHarmonic
