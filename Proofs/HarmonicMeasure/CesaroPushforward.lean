module

public import Mathlib.Dynamics.Ergodic.EmpiricalMeasure

@[expose] public section


/-!
# Actual Cesaro averages of iterated pushforwards of a probability law

This generalizes Mathlib's actual orbit-empirical construction from a Dirac
law to any probability law. It reuses the same Birkhoff telescope and cluster
point strategy of Jeremy Parker and Lua Viana Reis (pinned Mathlib,
Dynamics/Ergodic/EmpiricalMeasure.lean), rather than postulating an invariant
measure or a convergent average. All measures below are actual pushforwards.
-/
noncomputable section
open Filter Set Function MeasureTheory Metric
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace HarmonicMeasure.Symbolic
variable {Y : Type*} [MeasurableSpace Y]

def cesaroPush (f : Y → Y) (μ : Measure Y) (n : ℕ) : Measure Y :=
  birkhoffAverage NNReal (fun ν : Measure Y => ν.map f) id (n+1) μ

theorem iterate_map_eq (f : Y → Y) (hf : Measurable f) (μ : Measure Y) (n : ℕ) :
    (fun ν : Measure Y => ν.map f)^[n] μ=μ.map (f^[n]) := by
  induction n generalizing μ with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply,ih,Measure.map_map (hf.iterate n) hf]
    rfl

theorem iterate_map_isProbability (f : Y → Y) (hf : Measurable f)
    (μ : Measure Y) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure ((fun ν : Measure Y => ν.map f)^[n] μ) := by
  rw [iterate_map_eq f hf]
  constructor
  rw [Measure.map_apply (hf.iterate n) MeasurableSet.univ]
  simp

theorem cesaroPush_isProbability (f : Y → Y) (hf : Measurable f)
    (μ : Measure Y) [IsProbabilityMeasure μ] (n : ℕ) : IsProbabilityMeasure (cesaroPush f μ n) := by
  have hmass (j : ℕ) : ((fun ν : Measure Y => ν.map f)^[j] μ) univ=1 := by
    have := iterate_map_isProbability f hf μ j
    exact measure_univ
  constructor
  simp [cesaroPush,birkhoffAverage,birkhoffSum,hmass,ENNReal.smul_def,ENNReal.inv_mul_cancel]

/-- The measure-average integration identity with genuinely separate orbit
and measured-space types; this is the finite-sum proof used by Mathlib. -/
theorem integral_birkhoffAverage_measure_general {Z : Type*}
    (T : Z → Z) (g : Y → ℝ) (z : Z) (M : Z → Measure Y) {n : ℕ}
    (hg : ∀ k∈Finset.range n,Integrable g (M (T^[k] z))) :
    (∫ y,g y ∂birkhoffAverage NNReal T M n z)=
      birkhoffAverage NNReal T (fun w => ∫ y,g y ∂M w) n z := by
  have hs : (∫ y,g y ∂birkhoffSum T M n z)=
      birkhoffSum T (fun w => ∫ y,g y ∂M w) n z := integral_finsetSum_measure hg
  simp [birkhoffAverage,hs]

variable [TopologicalSpace Y] [BorelSpace Y]

theorem integral_cesaroPush (f : Y → Y) (hf : Continuous f)
    (μ : Measure Y) [IsProbabilityMeasure μ] (g : Y →ᵇ ℝ) (n : ℕ) :
    (∫ y,g y ∂cesaroPush f μ n)=
      birkhoffAverage NNReal (fun ν : Measure Y => ν.map f)
        (fun ν => ∫ y,g y ∂ν) (n+1) μ := by
  apply integral_birkhoffAverage_measure_general
  intro k _
  change Integrable (fun y => g y) ((fun ν : Measure Y => ν.map f)^[k] μ)
  letI : IsProbabilityMeasure ((fun ν : Measure Y => ν.map f)^[k] μ) :=
    iterate_map_isProbability f hf.measurable μ k
  exact g.integrable _

theorem integral_iterate_map_norm_le (f : Y → Y) (hf : Continuous f)
    (μ : Measure Y) [IsProbabilityMeasure μ] (g : Y →ᵇ ℝ) (n : ℕ) :
    ‖∫ y,g y ∂((fun ν : Measure Y => ν.map f)^[n] μ)‖≤‖g‖ := by
  letI : IsProbabilityMeasure ((fun ν : Measure Y => ν.map f)^[n] μ) :=
    iterate_map_isProbability f hf.measurable μ n
  simpa only [probReal_univ,mul_one] using
    (norm_integral_le_of_norm_le_const
      (μ := ((fun ν : Measure Y => ν.map f)^[n] μ))
      (f := fun y => g y) (ae_of_all _ (g.norm_coe_le_norm)))

end HarmonicMeasure.Symbolic
