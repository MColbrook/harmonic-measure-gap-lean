module

public import HarmonicMeasure.SelfSimilarDimensionLower
public import HarmonicMeasure.PrefixTailDigits

@[expose] public section


/-! Exact natural-log Lyapunov for the actual ratios mesh_i/L, including
the global enlargement term. No asymptotic or digit weighting is assumed. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped BigOperators ENNReal NNReal Topology
namespace HarmonicMeasure.WitnessEntropy
open SelfSimilar Symbolic
set_option maxHeartbeats 600000
variable {I : Type*} [Fintype I]

theorem finite_mesh_enlargement_identity (q mesh : I → ℝ) (L : ℝ)
    (hSum : ∑i,q i=1) (hMesh : ∀i,0< mesh i) (hL : 0< L) :
    (∑i,q i*(-Real.log (mesh i/L)))=(∑i,q i*(-Real.log (mesh i)))+Real.log L := by
  calc
    (∑i,q i*(-Real.log (mesh i/L)))=
        (∑i,(q i*(-Real.log (mesh i))+q i*Real.log L)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Real.log_div (hMesh i).ne' hL.ne']
      ring
    _=(∑i,q i*(-Real.log (mesh i)))+Real.log L := by
      rw [Finset.sum_add_distrib,←Finset.sum_mul,hSum,one_mul]

variable [MeasurableSpace I] [MeasurableSingletonClass I]
variable {X : Type*} [MetricSpace X] [Nontrivial X]

theorem actual_lyapunov_mesh_enlargement (S : SimilaritySystem I X)
    (ν : Measure (ℕ→I)) [IsProbabilityMeasure ν]
    (mesh : I → ℝ) (L : ℝ) (hMesh : ∀i,0< mesh i) (hL : 0< L)
    (hRatio : ∀i,(Dilation.ratio (S.maps i) : ℝ)=mesh i/L) :
    S.lyapunov ν=(∑i,digitWeights ν i*(-Real.log (mesh i)))+Real.log L := by
  rw [S.lyapunov_eq_digit_sum]
  have h := finite_mesh_enlargement_identity (digitWeights ν) mesh L (digitWeights_sum ν) hMesh hL
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hRatio i]
  rfl

end HarmonicMeasure.WitnessEntropy
