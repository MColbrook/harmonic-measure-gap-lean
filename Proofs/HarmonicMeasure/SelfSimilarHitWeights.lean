module

public import HarmonicMeasure.SelfSimilarHitPartition

@[expose] public section


/-! Actual real first-piece probabilities are the normalized Brownian landing
weights used by the finite entropy algebra. The finite-hit denominator is
strictly positive for every compact nonpolar attractor inside the sphere. -/
noncomputable section
open Filter Set Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Potential HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Heat
open MarkovProcess
variable {d : ℕ} [NeZero d] {I : Type*} [Fintype I]
  [TopologicalSpace I] [DiscreteTopology I]

theorem selfSimilar_sphere_finite_hit_real_pos
    (hd : 3 ≤ d) (S : SelfSimilar.SimilaritySystem I (Ambient d))
    (hSB : S.attractor⊆Metric.ball 0 (2 : ℝ))
    (hcap : newtonianCapacityOn d S.attractor≠0) :
    let ν := brownianPathLaw d (translatedUniformSphereMeasure d (by omega) 0 2)
    0 < ν.real {ω | ContinuousPath.exitTime S.attractorᶜ ω < ⊤} := by
  intro ν
  have hNonzero : ν {ω | ContinuousPath.exitTime S.attractorᶜ ω < ⊤}≠0 := by
    rw [brownianPathLaw_sphere_finite_hit_mass d hd 0 (by norm_num : (0 : ℝ) < 2)
      S.attractor S.attractor_compact hSB]
    exact mul_ne_zero (newtonianSphereLevel_ne_zero_of_pos_radius d (by norm_num)) hcap
  exact ENNReal.toReal_pos hNonzero (measure_ne_top ν _)

theorem selfSimilarFirstPiece_real_normalized_weight
    (hd : 3 ≤ d) (S : SelfSimilar.SimilaritySystem I (Ambient d))
    (hSB : S.attractor⊆Metric.ball 0 (2 : ℝ))
    (hcap : newtonianCapacityOn d S.attractor≠0) (i : I) :
    let ν := brownianPathLaw d (translatedUniformSphereMeasure d (by omega) 0 2)
    ν.real (selfSimilarFirstPieceEvent S i)/
      ν.real {ω | ContinuousPath.exitTime S.attractorᶜ ω < ⊤}=
        (canonicalEquilibriumProbability d hd S.attractor S.attractor_compact hcap :
          Measure (Ambient d)).real (S.maps i '' S.attractor) := by
  intro ν
  have h := brownianPathLaw_sphere_normalized_hitEvent d hd 0 (by norm_num : (0 : ℝ) < 2)
    S.attractor S.attractor_compact hSB hcap (S.maps i '' S.attractor)
    (selfSimilarFirstPiece_compact S i).measurableSet
  have hh := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_div] at hh
  exact hh

end HarmonicMeasure.Heat
