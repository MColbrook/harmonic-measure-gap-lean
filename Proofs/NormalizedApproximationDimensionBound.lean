module

public import GeometricSelfSimilarBounds
public import NormalizedCompactGlobalReduction
public import HarmonicMeasure.NormalizedSelfSimilarApproximation

@[expose] public section


/-! Passing a uniform actual self-similar dimension bound through the
constructed approximation output. This logical helper keeps its approximation
input explicit; the final main theorem discharges it by the construction.
The ENNReal liminf passage avoids any conditional-order boundedness issue. -/
noncomputable section
set_option autoImplicit false
open Set Function Metric MeasureTheory Filter
open HarmonicMeasure.Potential HarmonicMeasure.SelfSimilar
open scoped NNReal ENNReal Topology
namespace HarmonicMeasure.Paper

theorem canonical_relaxation_bound_of_normalized_approximation
    (d : ℕ) [NeZero d] (hd : 3≤d)
    (E : Set (Euclidean d)) (hE : IsCompact E) (hcap : newtonianCapacityOn d E≠0)
    (A : ℕ → ℝ)
    (P : Approximation.NormalizedSelfSimilarApproximation d hd E hE hcap A
      (upperHausdorffDim (canonicalEquilibriumProbability d hd E hE hcap : Measure (Euclidean d))).toReal) :
    upperHausdorffDim (canonicalEquilibriumProbability d hd E hE hcap : Measure (Euclidean d))≤
      ENNReal.ofReal ((d : ℝ)-1+Relaxation.value (d-1)) := by
  have hUpper (j : ℕ) : (P.dimension j : ENNReal)≤ENNReal.ofReal ((d : ℝ)-1+Relaxation.value (d-1)) := by
    have h := canonical_geometric_selfSimilar_relaxation_bound d (P.system j) hd
      (P.homotheties j) ((P.half_ball j).trans ball_subset_closedBall)
      (P.into_two j) (P.separated_two j) (P.nonpolar j)
    rw [(P.exact_dimension j).2,ENNReal.coe_toReal] at h
    simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal h
  have hLimit : liminf (fun j => (P.dimension j : ENNReal)) atTop≤
      ENNReal.ofReal ((d : ℝ)-1+Relaxation.value (d-1)) := by
    calc
      _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal ((d : ℝ)-1+Relaxation.value (d-1))) atTop :=
        liminf_le_liminf (Eventually.of_forall hUpper)
      _ = _ := liminf_const _
  have h := P.dimension_liminf_ennreal.trans hLimit
  rwa [ENNReal.ofReal_toReal (upperHausdorffDim_euclidean_ne_top d _)] at h

theorem dimensionSup_le_relaxation_of_normalized_approximations
    (d : ℕ) [NeZero d] (hd : 3≤d)
    (hApprox : ∀ (E : Set (Euclidean d)) (hE : IsCompact E) (hcap : newtonianCapacityOn d E≠0),
      E⊆closedBall (0 : Euclidean d) (1/4) →
        Nonempty (Approximation.NormalizedSelfSimilarApproximation d hd E hE hcap
          (fun j : ℕ => (j : ℝ)+2)
          (upperHausdorffDim (canonicalEquilibriumProbability d hd E hE hcap : Measure (Euclidean d))).toReal)) :
    HarmonicMeasure.Analytic.dimensionSup d≤(d : ℝ)-1+Relaxation.value (d-1) := by
  have hm : 2≤d-1 := by omega
  have hv : 0<Relaxation.value (d-1) :=
    (Obstruction.lowerBound_pos (m := d-1) hm).trans_le (Relaxation.lowerBound_le_value hm)
  have hdR : (3 : ℝ)≤d := by exact_mod_cast hd
  apply dimensionSup_le_of_normalized_compact_bound d hd _ (by linarith)
  intro E hE hcap hQuarter
  obtain ⟨P⟩ := hApprox E hE hcap hQuarter
  exact canonical_relaxation_bound_of_normalized_approximation d hd E hE hcap _ P

end HarmonicMeasure.Paper
