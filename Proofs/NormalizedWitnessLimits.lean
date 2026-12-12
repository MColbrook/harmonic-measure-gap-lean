module

public import NormalizedFineWitness

@[expose] public section


/-! Passing actual finite event masses through the limiting nonzero hitting
normalizer. The event/mismatch limits remain explicit measure statements;
no stochastic estimate, entropy bound or dimensional conclusion is assumed. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped BigOperators Topology
namespace HarmonicMeasure.WitnessEntropy
set_option maxHeartbeats 600000
universe u
variable {Ω : Type*} [MeasurableSpace Ω]
variable {I : ℕ → Type u} [∀ n, Fintype (I n)]
variable (μ : Measure Ω) [IsFiniteMeasure μ]

theorem event_normalizer_eventually_positive (H : ℕ → Set Ω) (d : ℝ)
    (hd : 0 < d) (hDen : Tendsto (fun n => μ.real (H n)) atTop (𝓝 d)) :
    ∀ᶠ n in atTop, 0 < μ.real (H n) := by
  exact (tendsto_order.mp hDen).1 0 hd

theorem normalizedEventWitness_sum_tendsto
    (J : ∀ n, I n → Set Ω) (H A : ℕ → Set Ω)
    (hJ : ∀ n i, MeasurableSet (J n i)) (hA : ∀ n, MeasurableSet (A n))
    (hDisj : ∀ n, Pairwise (fun i j => Disjoint (J n i) (J n j)))
    (hUnion : ∀ n, (⋃ i, J n i)=H n) (hAH : ∀ n, A n⊆H n)
    (a d : ℝ) (hd : 0 < d)
    (hMass : Tendsto (fun n => μ.real (A n)) atTop (𝓝 a))
    (hDen : Tendsto (fun n => μ.real (H n)) atTop (𝓝 d)) :
    Tendsto (fun n => ∑ i, normalizedEventWitness μ (J n) (H n) (A n) i)
      atTop (𝓝 (a/d)) := by
  apply (hMass.div hDen hd.ne').congr'
  exact Eventually.of_forall fun n =>
    (normalizedEventWitness_sum μ (J n) (H n) (A n) (hJ n) (hA n)
      (hDisj n) (hUnion n) (hAH n)).symm

theorem normalizedEventWitness_fine_residual_tendsto_zero
    (J : ∀ n, I n → Set Ω) (H A : ℕ → Set Ω) (fine : ∀ n, Finset (I n))
    (hJ : ∀ n i, MeasurableSet (J n i)) (hA : ∀ n, MeasurableSet (A n))
    (hDisj : ∀ n, Pairwise (fun i j => Disjoint (J n i) (J n j)))
    (hAF : ∀ n, A n⊆⋃ i∈fine n, J n i)
    (d : ℝ) (hd : 0 < d)
    (hError : Tendsto (fun n => μ.real ((⋃ i∈fine n, J n i)\A n)) atTop (𝓝 0))
    (hDen : Tendsto (fun n => μ.real (H n)) atTop (𝓝 d)) :
    Tendsto (fun n => (fine n).sum (fun i =>
      normalizedEventPieceWeights μ (J n) (H n) i-
        normalizedEventWitness μ (J n) (H n) (A n) i)) atTop (𝓝 0) := by
  have hQ : Tendsto (fun n => (fine n).sum (fun i =>
      normalizedEventPieceWeights μ (J n) (H n) i-
        normalizedEventWitness μ (J n) (H n) (A n) i)) atTop (𝓝 (0/d)) := by
    apply (hError.div hDen hd.ne').congr'
    exact Eventually.of_forall fun n =>
      (normalizedEventWitness_fine_residual μ (J n) (H n) (A n) (fine n)
        (hJ n) (hA n) (hDisj n) (hAF n)).symm
  simpa only [zero_div] using hQ

theorem normalizedEventWitness_eventual_uniform_growth
    (J : ∀ n, I n → Set Ω) (H A : ℕ → Set Ω) (fine : ∀ n, Finset (I n))
    (scale : ∀ n, I n → ℝ) (s C d : ℝ) (hC : 0 < C) (hd : 0 < d)
    (hDen : Tendsto (fun n => μ.real (H n)) atTop (𝓝 d))
    (hScale : ∀ᶠ n in atTop, ∀ i∈fine n, 0 < scale n i)
    (hNum : ∀ᶠ n in atTop, ∀ i∈fine n,
      μ.real (A n∩J n i) ≤ C*(scale n i)^s) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ n in atTop, ∀ i∈fine n,
      normalizedEventWitness μ (J n) (H n) (A n) i ≤ C'*(scale n i)^s := by
  refine ⟨C/(d/2), div_pos hC (half_pos hd), ?_⟩
  have hSmall : ∀ᶠ n in atTop, d/2 ≤ μ.real (H n) :=
    ((tendsto_order.mp hDen).1 (d/2) (half_lt_self hd)).mono (fun _ hn => hn.le)
  filter_upwards [hSmall, hScale, hNum] with n hn hs hN
  intro i hi
  exact normalizedEventWitness_growth_bound μ (J n) (H n) (A n) i C (scale n i) s
    (d/2) hC.le (hs i hi) (half_pos hd) hn (hN i hi)

end HarmonicMeasure.WitnessEntropy
