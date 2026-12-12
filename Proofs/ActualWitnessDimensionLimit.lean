module

public import ActualWitnessRatioLimit
public import HarmonicMeasure.CodingMeasureDomination
public import HarmonicMeasure.SelfSimilarDensityDimension

@[expose] public section


/-! Actual physical exact dimensions from the Section7 finite witnesses.
The ergodic companion is constructed from the genuine coarse prefix comparison,
not assumed. Its SMB/Birkhoff rate and physical dimension, and bounded mutual
measure transport, are reused from the checked library. Only the literal
finite witness/scale conditions and their mass/error limits remain inputs;
this is not an assertion that Brownian hit matching has been proved here. -/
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

theorem exists_actual_coded_dimension_lower_of_witnesses
    (S : ∀n,SimilaritySystem (I n) X)
    (rho : ∀n,Measure (ℕ→I n)) [∀n,IsProbabilityMeasure (rho n)] {a b : ℝ}
    (hPrefix : ∀n,PrefixComparison (rho n) a b) (ha : 0 < a) (hb : 0 < b)
    (w mesh scale : ∀n,I n → ℝ) (fine : ∀n,Finset (I n))
    (N coarse L : ℕ → ℝ) (s C C0 η B M0 : ℝ)
    (hs : 0 ≤ s) (hC : 0 < C) (hC0 : 0 ≤ C0) (hη : 0 ≤ η) (hB : 0 ≤ B) (hM0 : 0 < M0)
    (hNlim : Tendsto N atTop atTop)
    (hFin : ∀ᶠ n in atTop,MeshWitnessConditions (digitWeights (rho n)) (w n) (mesh n) (scale n) (fine n)
      s C (N n) (C0*N n) (coarse n) (η*N n+B))
    (hL : ∀ᶠ n in atTop,1 ≤ L n)
    (hRatio : ∀ᶠ n in atTop,∀i,(Dilation.ratio ((S n).maps i) : ℝ)=mesh n i/L n)
    (hMass : Tendsto (fun n => ∑i,w n i) atTop (𝓝 M0))
    (hBad : Tendsto (fun n => (fine n).sum (fun i => digitWeights (rho n) i-w n i)) atTop (𝓝 0))
    (hCoarse : Tendsto (fun n => coarse n/N n) atTop (𝓝 0))
    (hEnlargement : Tendsto (fun n => Real.log (L n)/N n) atTop (𝓝 0)) :
    ∃dim : ℕ → ℝ≥0,
      (∀n,HarmonicMeasure.IsExactDimensional ((S n).codedMeasure (rho n)) (dim n) ∧
        HarmonicMeasure.upperHausdorffDim ((S n).codedMeasure (rho n))=(dim n : ℝ≥0∞)) ∧
      ∀δ : ℝ,0 < δ → ∀ᶠ n in atTop,s-(s*η)/(a*M0/2)-δ ≤ (dim n : ℝ) := by
  classical
  choose ν hErg hLo hHi hTail hCluster using fun n => (hPrefix n).exists_ergodic_companion ha hb
  let τ : ∀n,Measure (ℕ→I n) := fun n => (ν n : Measure (ℕ→I n))
  letI : ∀n,IsProbabilityMeasure (τ n) := fun n => by
    change IsProbabilityMeasure (ν n : Measure (ℕ→I n))
    infer_instance
  have hLimit := actual_companion_witness_ratio_limit S τ rho hErg hTail ha hb
    w mesh scale fine N coarse L s C C0 η B M0 hs hC hC0 hη hB hM0 hNlim hFin hL hRatio
    hMass hBad hCoarse hEnlargement
  have hEach (n : ℕ) : ∃dim : ℝ≥0,(dim : ℝ)=futureEntropy (τ n)/(S n).lyapunov (τ n) ∧
      HarmonicMeasure.IsExactDimensional ((S n).codedMeasure (rho n)) dim ∧
      HarmonicMeasure.upperHausdorffDim ((S n).codedMeasure (rho n))=(dim : ℝ≥0∞) := by
    obtain ⟨hCodeHi,hCodeInv⟩ := (S n).codedMeasure_mutual_domination_of_comparison (rho n) (τ n) ha (hLo n) (hHi n)
    exact (S n).exists_dimension_of_mutual_ergodic_domination (hErg n) ((S n).codedMeasure (rho n))
      hb (inv_pos.mpr ha) hCodeHi hCodeInv
  choose dim hEq hExact hDim using hEach
  refine ⟨dim,fun n => ⟨hExact n,hDim n⟩,?_⟩
  intro δ hδ
  filter_upwards [hLimit δ hδ] with n hn
  rwa [←hEq n] at hn

end HarmonicMeasure.WitnessEntropy
