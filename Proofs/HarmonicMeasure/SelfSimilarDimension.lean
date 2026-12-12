module

public import HarmonicMeasure.SelfSimilarBalls
public import HarmonicMeasure.MeasureBallInterpolation
public import HarmonicMeasure.SelfSimilarMeasureCoding

@[expose] public section


/-!
# Physical exact dimensionality from actual prefix mass limits

This module proves the full ball/cylinder interpolation in the actual metric
space with the actual variable products. The prefix quotient limit remains
an explicit premise here; the ergodic module will derive it from actual SMB
and Birkhoff. The resulting measure is the genuine coding pushforward.
-/
noncomputable section
open Filter Set Function Metric MeasureTheory
open scoped NNReal ENNReal Topology
namespace HarmonicMeasure.SelfSimilar.SimilaritySystem
variable {I X : Type*} [Fintype I] [MetricSpace X] [Nontrivial X] [CompleteSpace X]
variable [TopologicalSpace I] [DiscreteTopology I]
variable [MeasurableSpace I] [BorelSpace I] [MeasurableSpace X] [BorelSpace X]
variable (S : SimilaritySystem I X)

theorem tendsto_localLogRatio_of_prefix_limit (ν : Measure (ℕ → I))
    [IsProbabilityMeasure ν] (x : ℕ → I)
    (hpos : ∀ n : ℕ, 0 < (ν {y | PiNat.res y n=PiNat.res x n}).toReal)
    {s : ℝ} (hlim : Tendsto (fun n : ℕ =>
      Real.log (ν {y | PiNat.res y n=PiNat.res x n}).toReal / Real.log (S.wordRadius x n))
      atTop (𝓝 s)) :
    Tendsto (HarmonicMeasure.localLogRatio (S.codedMeasure ν) (S.coding x))
      (𝓝[>] (0 : ℝ)) (𝓝 s) := by
  obtain ⟨δ,hδ,hsep⟩ := S.exists_uniform_separation
  exact HarmonicMeasure.tendsto_localLogRatio_of_mass_scales (S.codedMeasure ν)
    (S.coding x) (S.geometricScales x) (fun n => ν {y | PiNat.res y n=PiNat.res x n})
    hpos (fun n => measure_ne_top ν _) (by positivity : 0<diam S.carrier+1) hδ
    (fun n _ hr => S.prefix_le_codedMeasure_ball ν x n hr)
    (fun n _ hr => S.codedMeasure_ball_le_prefix ν δ hδ hsep x n hr) hlim

/-- The actual coding embedding transfers every a.e. prefix limit to physical balls. -/
theorem codedMeasure_isExactDimensional_of_prefix_limits (ν : Measure (ℕ → I))
    [IsProbabilityMeasure ν] (s : NNReal)
    (hprefix : ∀ᵐ x ∂ν, (∀ n : ℕ, 0 < (ν {y | PiNat.res y n=PiNat.res x n}).toReal) ∧
      Tendsto (fun n : ℕ => Real.log (ν {y | PiNat.res y n=PiNat.res x n}).toReal /
        Real.log (S.wordRadius x n)) atTop (𝓝 (s : ℝ))) :
    HarmonicMeasure.IsExactDimensional (S.codedMeasure ν) s := by
  constructor
  · intro hz
    have h := congrArg (fun μ : Measure X => μ univ) hz
    simpa using h
  · rw [ae_iff,codedMeasure,S.coding_measurableEmbedding.map_apply]
    change ν {x | ¬Tendsto (HarmonicMeasure.localLogRatio (S.codedMeasure ν) (S.coding x))
      (𝓝[>] (0 : ℝ)) (𝓝 (s : ℝ))}=0
    rw [← ae_iff]
    filter_upwards [hprefix] with x hx
    exact S.tendsto_localLogRatio_of_prefix_limit ν x hx.1 hx.2

variable [SecondCountableTopology X]

/-- Canonical upper Hausdorff dimension, with the full physical prefix-limit result. -/
theorem upperHausdorffDim_codedMeasure_of_prefix_limits (ν : Measure (ℕ → I))
    [IsProbabilityMeasure ν] (s : NNReal)
    (hprefix : ∀ᵐ x ∂ν, (∀ n : ℕ, 0 < (ν {y | PiNat.res y n=PiNat.res x n}).toReal) ∧
      Tendsto (fun n : ℕ => Real.log (ν {y | PiNat.res y n=PiNat.res x n}).toReal /
        Real.log (S.wordRadius x n)) atTop (𝓝 (s : ℝ))) :
    HarmonicMeasure.upperHausdorffDim (S.codedMeasure ν) = (s : ℝ≥0∞) :=
  (S.codedMeasure_isExactDimensional_of_prefix_limits ν s hprefix).upperHausdorffDim_eq

end HarmonicMeasure.SelfSimilar.SimilaritySystem
