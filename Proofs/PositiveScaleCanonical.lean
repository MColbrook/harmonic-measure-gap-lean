module

public import PositiveScaleGeometry
public import PositiveScaleDimension
public import PositiveHomothety
public import HarmonicMeasure.SelfSimilarMeasureCoding

@[expose] public section


/-! Actual canonical equilibrium probability and exact dimension of the
positive-scale system. Capacity and the minimizing probability are transported
by the accepted Newtonian similarity/uniqueness theorems; no identification
or minimizing-energy premise for the new system is assumed. The original
canonical symbolic law codes exactly the new canonical spatial probability. -/
noncomputable section
open Set Function Metric MeasureTheory
open scoped NNReal ENNReal Topology
namespace HarmonicMeasure.Potential

theorem positiveHomothety_zero_function (d : ℕ) (r : NNReal) (hr : r≠0) :
    (positiveHomothety d (0 : Euclidean d) r hr : Euclidean d → Euclidean d)=
      (fun x : Euclidean d => (r : ℝ) • x) := by
  funext x
  rw [positiveHomothety_apply, zero_add]

end HarmonicMeasure.Potential
namespace HarmonicMeasure.SelfSimilar.SimilaritySystem
open HarmonicMeasure.Potential
variable {d : ℕ} [NeZero d]
variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]
variable (S : SimilaritySystem I (Euclidean d)) (r : ℝ) (hr : 0 < r)

theorem positiveScale_capacity :
    newtonianCapacityOn d (S.positiveScale r hr).attractor=
      (ENNReal.ofReal r)^(d-2)*newtonianCapacityOn d S.attractor := by
  let rr : NNReal := ⟨r, hr.le⟩
  have hrr : rr≠0 := by
    intro h
    exact hr.ne' (congrArg (fun t : NNReal => (t : ℝ)) h)
  have h := newtonianCapacityOn_image_positiveHomothety d (0 : Euclidean d) rr hrr S.attractor
  rw [positiveHomothety_zero_function] at h
  rw [positiveScale_attractor]
  have hCoef : ENNReal.ofReal r=(rr : ENNReal) := ENNReal.ofReal_coe_nnreal (p := rr)
  rw [hCoef]
  exact h

theorem positiveScale_capacity_ne_zero (hcap : newtonianCapacityOn d S.attractor≠0) :
    newtonianCapacityOn d (S.positiveScale r hr).attractor≠0 := by
  rw [positiveScale_capacity]
  exact mul_ne_zero (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr).ne') hcap

theorem positiveScale_canonical_probability (hd : 3 ≤ d)
    (hcap : newtonianCapacityOn d S.attractor≠0) :
    (canonicalEquilibriumProbability d hd S.attractor S.attractor_compact hcap).map
      (fun x : Euclidean d => r • x)=
      canonicalEquilibriumProbability d hd (S.positiveScale r hr).attractor
        (S.positiveScale r hr).attractor_compact (S.positiveScale_capacity_ne_zero r hr hcap) := by
  let rr : NNReal := ⟨r, hr.le⟩
  have hrr : rr≠0 := by
    intro h
    exact hr.ne' (congrArg (fun t : NNReal => (t : ℝ)) h)
  have h := canonicalEquilibriumProbability_map_homeomorph_scaled d hd
    (positiveHomothety d (0 : Euclidean d) rr hrr) rr hrr
    (positiveHomothety_edist d 0 rr hrr) S.attractor S.attractor_compact hcap
  have he : (fun x : Euclidean d => r • x)=
      (positiveHomothety d (0 : Euclidean d) rr hrr : Euclidean d → Euclidean d) := by
    funext x
    change r • x=(0 : Euclidean d)+r • x
    exact (zero_add _).symm
  convert h using 1 <;> congr 1
  all_goals
    first
    | exact he
    | rw [positiveScale_attractor]
      exact congrArg (fun f : Euclidean d → Euclidean d => f '' S.attractor) he

theorem positiveScale_canonical_codedMeasure (hd : 3 ≤ d)
    (hcap : newtonianCapacityOn d S.attractor≠0) :
    (S.positiveScale r hr).codedMeasure
      (S.symbolicMeasure (canonicalEquilibriumProbability d hd S.attractor S.attractor_compact hcap :
        Measure (Euclidean d)))=
      (canonicalEquilibriumProbability d hd (S.positiveScale r hr).attractor
        (S.positiveScale r hr).attractor_compact (S.positiveScale_capacity_ne_zero r hr hcap) :
          Measure (Euclidean d)) := by
  rw [positiveScale_codedMeasure, S.codedMeasure_symbolicMeasure _
    (canonicalEquilibriumProbability_carried d hd S.attractor S.attractor_compact hcap)]
  simpa only [ProbabilityMeasure.toMeasure_map] using
    congrArg (fun ν : ProbabilityMeasure (Euclidean d) => (ν : Measure (Euclidean d)))
      (S.positiveScale_canonical_probability r hr hd hcap)

theorem positiveScale_canonical_exactDimensional (hd : 3 ≤ d)
    (hcap : newtonianCapacityOn d S.attractor≠0) (s : NNReal)
    (hExact : HarmonicMeasure.IsExactDimensional
      (canonicalEquilibriumProbability d hd S.attractor S.attractor_compact hcap :
        Measure (Euclidean d)) s) :
    HarmonicMeasure.IsExactDimensional
      (canonicalEquilibriumProbability d hd (S.positiveScale r hr).attractor
        (S.positiveScale r hr).attractor_compact (S.positiveScale_capacity_ne_zero r hr hcap) :
          Measure (Euclidean d)) s := by
  have h := hExact.map_positiveScale r hr
  change HarmonicMeasure.IsExactDimensional
    (((canonicalEquilibriumProbability d hd S.attractor S.attractor_compact hcap).map
      (fun x : Euclidean d => r • x) : ProbabilityMeasure (Euclidean d)) :
        Measure (Euclidean d)) s at h
  rw [positiveScale_canonical_probability] at h
  exact h

end HarmonicMeasure.SelfSimilar.SimilaritySystem
