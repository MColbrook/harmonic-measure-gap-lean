module

public import HarmonicMeasure.CesaroEventBounds

@[expose] public section


/-! The genuine finite tail measure after a prefix. It is an actual restricted
pushforward, including prefixes of zero mass; no conditional division occurs. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal Topology
namespace HarmonicMeasure.Symbolic
open FractalGeometry
variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

def prefixTailMeasure (ν : Measure (ℕ → I)) {n : ℕ} (w : Fin n → I) : Measure (ℕ → I) :=
  (ν.restrict (futureCylinder w)).map (shiftPlus^[n])

theorem prefixTailMeasure_apply (ν : Measure (ℕ → I)) {n : ℕ} (w : Fin n → I)
    (D : Set (ℕ → I)) (hD : MeasurableSet D) :
    prefixTailMeasure ν w D=ν (futureCylinder w ∩ shiftPlus^[n] ⁻¹' D) := by
  have hθ : Measurable (shiftPlus : (ℕ → I) → ℕ → I) :=
    Measurable.of_eval fun k => measurable_pi_apply (k+1)
  rw [prefixTailMeasure,Measure.map_apply (hθ.iterate n) hD,
    Measure.restrict_apply ((hθ.iterate n) hD),inter_comm]

instance prefixTailMeasure_isFinite (ν : Measure (ℕ → I)) [IsFiniteMeasure ν]
    {n : ℕ} (w : Fin n → I) : IsFiniteMeasure (prefixTailMeasure ν w) := by
  constructor
  rw [prefixTailMeasure_apply ν w univ MeasurableSet.univ,preimage_univ,inter_univ]
  exact measure_lt_top ν _

structure PrefixTailComparison (ν rho : Measure (ℕ → I)) (a b : ℝ) : Prop where
  lower : ∀ (n : ℕ) (w : Fin n → I) (D : Set (ℕ → I)),MeasurableSet D →
    ENNReal.ofReal a*ν (futureCylinder w)*rho D≤
      ν (futureCylinder w ∩ shiftPlus^[n] ⁻¹' D)
  upper : ∀ (n : ℕ) (w : Fin n → I) (D : Set (ℕ → I)),MeasurableSet D →
    ν (futureCylinder w ∩ shiftPlus^[n] ⁻¹' D)≤
      ENNReal.ofReal b*ν (futureCylinder w)*rho D

end HarmonicMeasure.Symbolic
