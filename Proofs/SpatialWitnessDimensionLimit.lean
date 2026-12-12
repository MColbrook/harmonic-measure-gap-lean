module

public import ActualWitnessDimensionLimit
public import HarmonicMeasure.SpatialCompanionDimension
public import HarmonicMeasure.SpatialPrefixComparison

@[expose] public section


/-! Actual spatial Section7 dimension limit with literal first-piece masses.
The symbolic law, its digit weights, genuine coarse prefix comparison and
physical coded-law identity are all derived from the actual physical law.
Only the finite Brownian witness mass/scale/error conclusions remain inputs;
this module does not claim their stochastic source construction. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped BigOperators ENNReal NNReal Topology
namespace HarmonicMeasure.WitnessEntropy
open SelfSimilar Symbolic FractalGeometry
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096
universe u v
variable {I : ℕ → Type u} [∀n,Fintype (I n)] [∀n,MeasurableSpace (I n)]
  [∀n,MeasurableSingletonClass (I n)]
variable {X : Type v} [MetricSpace X] [Nontrivial X] [CompleteSpace X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable [∀n,TopologicalSpace (I n)] [∀n,DiscreteTopology (I n)] [∀n,BorelSpace (I n)]

theorem exists_actual_spatial_dimension_lower_of_witnesses
    (S : ∀n,SimilaritySystem (I n) X)
    (μ : ℕ → Measure X) [∀n,IsProbabilityMeasure (μ n)]
    (hFull : ∀n,μ n ((S n).attractor)ᶜ=0) {a b : ℝ}
    (hSpatial : ∀n,(S n).SpatialPrefixComparison (μ n) a b) (ha : 0 < a) (hb : 0 < b)
    (w mesh scale : ∀n,I n → ℝ) (fine : ∀n,Finset (I n))
    (N coarse L : ℕ → ℝ) (s C C0 η B M0 : ℝ)
    (hs : 0 ≤ s) (hC : 0 < C) (hC0 : 0 ≤ C0) (hη : 0 ≤ η) (hB : 0 ≤ B) (hM0 : 0 < M0)
    (hNlim : Tendsto N atTop atTop)
    (hFin : ∀ᶠ n in atTop,MeshWitnessConditions (fun i => (μ n (((S n).maps i) '' (S n).attractor)).toReal) (w n) (mesh n) (scale n) (fine n)
      s C (N n) (C0*N n) (coarse n) (η*N n+B))
    (hL : ∀ᶠ n in atTop,1 ≤ L n)
    (hRatio : ∀ᶠ n in atTop,∀i,(Dilation.ratio ((S n).maps i) : ℝ)=mesh n i/L n)
    (hMass : Tendsto (fun n => ∑i,w n i) atTop (𝓝 M0))
    (hBad : Tendsto (fun n => (fine n).sum (fun i => (μ n (((S n).maps i) '' (S n).attractor)).toReal-w n i)) atTop (𝓝 0))
    (hCoarse : Tendsto (fun n => coarse n/N n) atTop (𝓝 0))
    (hEnlargement : Tendsto (fun n => Real.log (L n)/N n) atTop (𝓝 0)) :
    ∃dim : ℕ → ℝ≥0,
      (∀n,HarmonicMeasure.IsExactDimensional (μ n) (dim n) ∧
        HarmonicMeasure.upperHausdorffDim (μ n)=(dim n : ℝ≥0∞)) ∧
      ∀δ : ℝ,0 < δ → ∀ᶠ n in atTop,s-(s*η)/(a*M0/2)-δ ≤ (dim n : ℝ) := by
  let rho : ∀n,Measure (ℕ→I n) := fun n => (S n).symbolicMeasure (μ n)
  letI : ∀n,IsProbabilityMeasure (rho n) := fun n => (S n).symbolicMeasure_isProbability (μ n) (hFull n)
  have hPrefix (n : ℕ) : PrefixComparison (rho n) a b :=
    SelfSimilar.SimilaritySystem.SpatialPrefixComparison.to_symbolic (S n) (hFull n) (hSpatial n)
  have hWeights (n : ℕ) : digitWeights (rho n)=(fun i => (μ n (((S n).maps i) '' (S n).attractor)).toReal) :=
    funext ((S n).digitWeights_symbolic_eq_piece (μ n) (hFull n))
  have hFinSym : ∀ᶠ n in atTop,MeshWitnessConditions (digitWeights (rho n)) (w n) (mesh n) (scale n) (fine n)
      s C (N n) (C0*N n) (coarse n) (η*N n+B) := by
    filter_upwards [hFin] with n hn
    rwa [hWeights n]
  have hBadSym : Tendsto (fun n => (fine n).sum (fun i => digitWeights (rho n) i-w n i)) atTop (𝓝 0) := by
    simpa only [hWeights] using hBad
  obtain ⟨dim,hDim,hLower⟩ := exists_actual_coded_dimension_lower_of_witnesses S rho hPrefix ha hb
    w mesh scale fine N coarse L s C C0 η B M0 hs hC hC0 hη hB hM0 hNlim hFinSym hL hRatio
    hMass hBadSym hCoarse hEnlargement
  refine ⟨dim,?_,hLower⟩
  intro n
  have hCode : (S n).codedMeasure (rho n)=μ n := (S n).codedMeasure_symbolicMeasure (μ n) (hFull n)
  simpa only [hCode] using hDim n

end HarmonicMeasure.WitnessEntropy
