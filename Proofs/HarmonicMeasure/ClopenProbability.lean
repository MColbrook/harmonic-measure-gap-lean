module

public import HarmonicMeasure.CesaroInvariant

@[expose] public section


noncomputable section
open Filter Set Function MeasureTheory
open scoped Topology BoundedContinuousFunction
namespace HarmonicMeasure.Symbolic
variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]

theorem integral_clopen_indicator (μ : Measure Y) [IsFiniteMeasure μ]
    (S : Set Y) (hS : IsClopen S) :
    (∫ y,(BoundedContinuousFunction.indicator S hS) y ∂μ)=μ.real S := by
  change (∫ y,S.indicator (fun _ => (1 : ℝ)) y ∂μ)=_
  rw [integral_indicator hS.isOpen.measurableSet,setIntegral_const]
  simp [measureReal_def]

theorem tendsto_clopen_mass {A : Type*} {F : Filter A} {u : A → ProbabilityMeasure Y}
    {ν : ProbabilityMeasure Y} (hν : Tendsto u F (𝓝 ν)) (S : Set Y) (hS : IsClopen S) :
    Tendsto (fun a => (u a : Measure Y).real S) F (𝓝 ((ν : Measure Y).real S)) := by
  simpa only [integral_clopen_indicator] using
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν)
      (BoundedContinuousFunction.indicator S hS)

end HarmonicMeasure.Symbolic
