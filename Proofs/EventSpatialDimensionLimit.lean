module

public import NormalizedWitnessLimits
public import SpatialWitnessDimensionLimit
public import DyadicMeshWitness

@[expose] public section


/-! From actual finite event masses to physical dimensions. All finite
witness conditions are derived from raw measurable partition, event-growth,
matching-error, and literal dyadic mesh data. The Brownian stochastic inputs
are explicit event statements to be supplied by the actual matching proofs;
no entropy estimate or dimension conclusion is assumed. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped BigOperators ENNReal NNReal Topology
namespace HarmonicMeasure.WitnessEntropy
open SelfSimilar Symbolic FractalGeometry
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096
universe u v w
variable {Ω : Type w} [MeasurableSpace Ω]
variable {I : ℕ → Type u} [∀ n, Fintype (I n)] [∀ n, MeasurableSpace (I n)]
  [∀ n, MeasurableSingletonClass (I n)]
variable {X : Type v} [MetricSpace X] [Nontrivial X] [CompleteSpace X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable [∀ n, TopologicalSpace (I n)] [∀ n, DiscreteTopology (I n)] [∀ n, BorelSpace (I n)]

theorem exists_actual_spatial_dimension_lower_of_event_witnesses
    (S : ∀ n, SimilaritySystem (I n) X)
    (μ : ℕ → Measure X) [∀ n, IsProbabilityMeasure (μ n)]
    (hFull : ∀ n, μ n ((S n).attractor)ᶜ=0) {a b : ℝ}
    (hSpatial : ∀ n, (S n).SpatialPrefixComparison (μ n) a b) (ha : 0 < a) (hb : 0 < b)
    (σ : Measure Ω) [IsFiniteMeasure σ]
    (J : ∀ n, I n → Set Ω) (H A : ℕ → Set Ω) (fine : ∀ n, Finset (I n))
    (hJ : ∀ n i, MeasurableSet (J n i)) (hA : ∀ n, MeasurableSet (A n))
    (hDisj : ∀ n, Pairwise (fun i j => Disjoint (J n i) (J n j)))
    (hUnion : ∀ n, (⋃ i, J n i)=H n)
    (hAF : ∀ n, A n⊆⋃ i∈fine n, J n i)
    (hWeights : ∀ n i, normalizedEventPieceWeights σ (J n) (H n) i=
      (μ n (((S n).maps i) '' (S n).attractor)).toReal)
    (mass0 den0 : ℝ) (hMass0 : 0 < mass0) (hDen0 : 0 < den0)
    (hMass : Tendsto (fun n => σ.real (A n)) atTop (𝓝 mass0))
    (hDen : Tendsto (fun n => σ.real (H n)) atTop (𝓝 den0))
    (hError : Tendsto (fun n => σ.real ((⋃ i∈fine n, J n i)\A n)) atTop (𝓝 0))
    (mesh scale level : ∀ n, I n → ℝ) (stage L : ℕ → ℝ) (s C C0 η : ℝ)
    (hs : 0 ≤ s) (hC : 0 < C) (hC0 : 0 ≤ C0) (hη : 0 ≤ η)
    (hStageLim : Tendsto stage atTop atTop)
    (hStage : ∀ᶠ n in atTop, 0 ≤ stage n)
    (hFineLevel : ∀ᶠ n in atTop, ∀ i∈fine n, stage n ≤ level n i ∧ level n i ≤ C0*stage n)
    (hFineMesh : ∀ᶠ n in atTop, ∀ i∈fine n, mesh n i=(2 : ℝ)^(-level n i))
    (hCoarseMesh : ∀ᶠ n in atTop, ∀ i∉fine n, mesh n i=(2 : ℝ)^(-Real.sqrt (stage n)))
    (hScale : ∀ᶠ n in atTop, ∀ i∈fine n, 0 < scale n i)
    (hNum : ∀ᶠ n in atTop, ∀ i∈fine n, σ.real (A n∩J n i) ≤ C*(scale n i)^s)
    (hBandRatio : ∀ᶠ n in atTop, ∀ i∈fine n, scale n i/mesh n i ≤ (2 : ℝ)^(η*stage n+2))
    (hL : ∀ᶠ n in atTop, 1 ≤ L n)
    (hRatio : ∀ᶠ n in atTop, ∀ i, (Dilation.ratio ((S n).maps i) : ℝ)=mesh n i/L n)
    (hSlow : Tendsto (fun n => Real.log (L n)/stage n) atTop (𝓝 0)) :
    ∃ dim : ℕ → ℝ≥0,
      (∀ n, HarmonicMeasure.IsExactDimensional (μ n) (dim n) ∧
        HarmonicMeasure.upperHausdorffDim (μ n)=(dim n : ℝ≥0∞)) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
        s-(s*η)/(a*(mass0/den0)/2)-δ ≤ (dim n : ℝ) := by
  let w : ∀ n, I n → ℝ := fun n i => normalizedEventWitness σ (J n) (H n) (A n) i
  obtain ⟨Cg, hCg, hGrowth⟩ := normalizedEventWitness_eventual_uniform_growth σ J H A fine
    scale s C den0 hC hDen0 hDen hScale hNum
  have hAH (n : ℕ) : A n⊆H n := by
    intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hAF n hx)
    obtain ⟨_, hxi⟩ := mem_iUnion.mp hxi
    rw [← hUnion n]
    exact mem_iUnion.mpr ⟨i, hxi⟩
  have hFin : ∀ᶠ n in atTop,
      MeshWitnessConditions (fun i => (μ n (((S n).maps i) '' (S n).attractor)).toReal)
        (w n) (mesh n) (scale n) (fine n) s Cg (stage n*Real.log 2)
        (C0*(stage n*Real.log 2)) (Real.sqrt (stage n)*Real.log 2)
        (η*(stage n*Real.log 2)+2*Real.log 2) := by
    filter_upwards [hStage, hFineLevel, hFineMesh, hCoarseMesh, hScale, hGrowth, hBandRatio]
      with n hSt hFL hFM hCM hSc hGr hBa
    apply dyadic_mesh_witness_conditions _ (w n) (mesh n) (scale n) (level n) (fine n)
      s Cg (stage n) C0 η hSt
    · exact fun i => normalizedEventWitness_nonnegative σ (J n) (H n) (A n) i
    · intro i
      rw [← hWeights n i]
      exact normalizedEventWitness_le_piece σ (J n) (H n) (A n) i
    · exact hFL
    · exact hFM
    · exact hCM
    · exact hSc
    · exact hGr
    · exact hBa
    · exact fun i hi => normalizedEventWitness_coarse_zero σ (J n) (H n) (A n)
        (fine n) (hDisj n) (hAF n) i hi
  have hWmass : Tendsto (fun n => ∑ i, w n i) atTop (𝓝 (mass0/den0)) :=
    normalizedEventWitness_sum_tendsto σ J H A hJ hA hDisj hUnion hAH
      mass0 den0 hDen0 hMass hDen
  have hWbad : Tendsto (fun n => (fine n).sum (fun i =>
      (μ n (((S n).maps i) '' (S n).attractor)).toReal-w n i)) atTop (𝓝 0) := by
    have h := normalizedEventWitness_fine_residual_tendsto_zero σ J H A fine
      hJ hA hDisj hAF den0 hDen0 hError hDen
    simpa only [w, hWeights] using h
  exact exists_actual_spatial_dimension_lower_of_witnesses S μ hFull hSpatial ha hb
    w mesh scale fine (fun n => stage n*Real.log 2)
    (fun n => Real.sqrt (stage n)*Real.log 2) L s Cg C0 η (2*Real.log 2) (mass0/den0)
    hs hCg hC0 hη (by positivity) (div_pos hMass0 hDen0)
    (dyadic_stage_normalization_tendsto_atTop atTop stage hStageLim) hFin hL hRatio hWmass hWbad
    (dyadic_coarse_relative_tendsto_zero atTop stage hStageLim)
    (dyadic_enlargement_relative_tendsto_zero atTop stage L hSlow)

end HarmonicMeasure.WitnessEntropy
