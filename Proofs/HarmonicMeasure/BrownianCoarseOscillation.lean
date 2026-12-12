module

public import HarmonicMeasure.HitIntervalDelta
public import HarmonicMeasure.BrownianPathMixture
public import HarmonicMeasure.CoarseScales

@[expose] public section


/-! The manuscript's actual k_n=2^(-sqrt n), surrounding uniform-sphere
Brownian start, and literal closed-interval oscillation yield a positive
decreasing delta_n with k_n=o(delta_n) and the original H_F error o(1). -/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Approximation
open MarkovProcess

theorem coarseMesh_antitone : Antitone coarseMesh := by
  intro n m hnm
  apply NNReal.coe_le_coe.mp
  change (2 : ℝ)^(-Real.sqrt (m : ℝ)) ≤ (2 : ℝ)^(-Real.sqrt (n : ℝ))
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact neg_le_neg (Real.sqrt_le_sqrt (by exact_mod_cast hnm))

theorem exists_brownian_coarse_oscillation_delta
    (d : ℕ) (hd : 1 ≤ d) (E : Set (Ambient d)) (hE : IsClosed E)
    (F : Set (Ambient d)) :
    let ν := Heat.brownianPathLaw d (translatedUniformSphereMeasure d hd 0 2)
    ∃ δ : ℕ → ℝ,(∀ n,0 < δ n) ∧ Antitone δ ∧ Tendsto δ atTop (𝓝 0) ∧
      Tendsto (fun n => (coarseMesh n : ℝ)/δ n) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop,4*(coarseMesh n : ℝ) ≤ δ n) ∧
      Tendsto (fun n => ν (hitIntervalOscillationEvent E (coarseMesh n : ℝ) (δ n/2)))
        atTop (𝓝 0) ∧
      Tendsto (fun n => ν (Heat.brownianHitEvent d Eᶜ F∩
        hitIntervalOscillationEvent E (coarseMesh n : ℝ) (δ n/2))) atTop (𝓝 0) := by
  intro ν
  obtain ⟨δ,hpos,hm,hzero,hratio,hmesh,herr⟩ :=
    exists_monotone_hit_interval_delta ν E hE coarseMesh coarseMesh_antitone coarseMesh_tendsto_zero
  refine ⟨δ,hpos,hm,hzero,hratio,hmesh,herr,?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr
    (Eventually.of_forall (fun _ => bot_le))
    (Eventually.of_forall (fun _ => measure_mono inter_subset_right))

end HarmonicMeasure.Approximation
