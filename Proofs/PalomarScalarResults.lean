module
public import PalomarScalarContracts
public import PalomarAnalyticStatementBridges
public import MainDimensionTheorem
public import HarmonicMeasure.Relaxation.Theorem
public import HarmonicMeasure.ScalarCertificate

/-! Literal compact scalar statements. Every definition is fixed by the
contracts, and the cubic uses actual integral moments on the full domain. -/
@[expose] public section

set_option backward.proofsInPublic true

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
namespace PalomarHarmonic.Proofs
open PalomarHarmonic.FixedScalarDefinitions

 theorem lemma_6_1 : ∃ Δ : ℝ,0<Δ ∧ ∀ t p : ℝ,0≤t → t≤2 → -2≤p →
    (329/500 : ℝ)*(p-(4/53 : ℝ)*t)+Δ≤cubic t p := by
  obtain ⟨Δ,hΔ,h⟩ := HarmonicMeasure.Scalar.cubic_certificate
  refine ⟨Δ,hΔ,?_⟩
  intro t p ht ht2 hp
  rw [cubic_eq_native t p ht]
  simpa only [HarmonicMeasure.Scalar.slope,HarmonicMeasure.Scalar.target] using h t p ⟨ht,ht2⟩ hp

 theorem corollary_6_2 : D 3<102/49 := by
  rw [D_eq_native]
  exact HarmonicMeasure.Paper.dimension_three_strict_bound

 theorem theorem_6_3 :
    (∀ m : ℕ,2 ≤ m → obstruction m ≤ scalarValue m) ∧
    Tendsto scalarValue atTop (𝓝 (Real.exp (-2))) ∧
    (1/13 : ℝ) ≤ scalarValue 2 ∧ scalarValue 2 < (4/49 : ℝ) := by
  have hv : scalarValue=HarmonicMeasure.Relaxation.value := funext scalarValue_eq
  have ho : obstruction=HarmonicMeasure.Obstruction.lowerBound := funext obstruction_eq
  rw [hv,ho]
  exact HarmonicMeasure.Relaxation.full_scalar_relaxation

end PalomarHarmonic.Proofs
