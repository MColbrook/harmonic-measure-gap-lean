module

public import GlobalApproximationData
public import HomothetySequenceLimits
public import HarmonicMeasure.CertifiedAssignmentCongruence

@[expose] public section


/-! The exact normalized sequence is transported under one actual fixed
positive homothety. This is a proved record transformer; existence of the
normalized record remains a separate construction until the final theorem. -/
noncomputable section
open Filter Set Function MeasureTheory Metric
open HarmonicMeasure.Potential HarmonicMeasure.SelfSimilar
open HarmonicMeasure.SelfSimilar.SimilaritySystem
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Approximation

noncomputable def NormalizedSelfSimilarApproximation.positiveScale
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) (E : Set (GridSpace d))
    (hE : IsCompact E) (hcapE : newtonianCapacityOn d E≠0)
    (A : ℕ → ℝ) (target : ℝ) (D : NormalizedSelfSimilarApproximation d hd E hE hcapE A target)
    (r : NNReal) (hr : r≠0) :
    SelfSimilarApproximation d hd ((positiveHomothety d 0 r hr) '' E)
      (hE.image (positiveHomothety d 0 r hr).continuous)
      (positiveHomothety_nonpolar d r hr E hcapE) A target := by
  let e := positiveHomothety d 0 r hr
  have hrp : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)
  let T := fun j => (D.system j).positiveScale (r : ℝ) hrp
  let K := fun j => (D.system j).attractor
  have hK (j : ℕ) : IsCompact (K j) := (D.system j).attractor_compact
  have hImage (j : ℕ) : (T j).attractor=e '' K j := by
    rw [positiveScale_attractor, positiveHomothety_zero_function]
  have hNonpolar (j : ℕ) : newtonianCapacityOn d (T j).attractor≠0 :=
    (D.system j).positiveScale_capacity_ne_zero (r : ℝ) hrp (D.nonpolar j)
  have hGeomTwo (j : ℕ) := (D.system j).positiveScale_normalized_geometry (r : ℝ) hrp 2
    (D.half_ball j) (D.separated_two j) (D.into_two j)
  have hGeomA (j : ℕ) := (D.system j).positiveScale_normalized_geometry (r : ℝ) hrp (A j)
    (D.half_ball j) (D.separated_prescribed j) (D.into_prescribed j)
  have hProbEq (j : ℕ) : canonicalEquilibriumProbability d hd (T j).attractor (T j).attractor_compact (hNonpolar j)=
      canonicalEquilibriumProbability d hd (e '' K j) ((hK j).image e.continuous)
        (positiveHomothety_nonpolar d r hr (K j) (D.nonpolar j)) :=
    canonicalEquilibriumProbability_eq_of_set_eq d hd _ _ _ _ _ _ (hImage j)
  have hChargeEq (j : ℕ) : canonicalCapacitaryFiniteMeasure d hd (T j).attractor (T j).attractor_compact=
      canonicalCapacitaryFiniteMeasure d hd (e '' K j) ((hK j).image e.continuous) :=
    canonicalCapacitaryFiniteMeasure_eq_of_set_eq d hd _ _ _ _ (hImage j)
  refine {
    radius := (r : ℝ)
    radius_pos := hrp
    card := D.card
    system := T
    half_ball := fun j => (hGeomTwo j).1
    homotheties := ?_
    ratios := ?_
    separated_two := fun j => (hGeomTwo j).2.1
    into_two := fun j => (hGeomTwo j).2.2
    separated_prescribed := fun j => (hGeomA j).2.1
    into_prescribed := fun j => (hGeomA j).2.2
    nonpolar := hNonpolar
    capacity_tendsto := ?_
    probability_tendsto := ?_
    charge_tendsto := ?_
    energy_tendsto := ?_
    dimension := D.dimension
    exact_dimension := ?_
    dimension_liminf := D.dimension_liminf
    dimension_liminf_ennreal := D.dimension_liminf_ennreal
  }
  · intro j i x
    have h := (D.system j).positiveScale_maps_affine_formula (r : ℝ) hrp
      (fun i => (D.system j).maps i 0) (fun i => (Dilation.ratio ((D.system j).maps i) : ℝ))
      (D.homotheties j) i x
    have h0 : (T j).maps i 0=(r : ℝ) • (D.system j).maps i 0 := by
      simp only [T, positiveScale_maps_apply, smul_zero]
    rw [h0]
    simpa only [T, positiveScale_ratio] using h
  · intro j i
    constructor
    · exact_mod_cast (pos_iff_ne_zero.mpr (Dilation.ratio_ne_zero ((T j).maps i)))
    · exact_mod_cast (T j).contracting i
  · have h := positiveHomothety_capacity_tendsto d r hr K E D.capacity_tendsto
    exact h.congr' (Eventually.of_forall (fun j => congrArg (newtonianCapacityOn d) (hImage j).symm))
  · have h := positiveHomothety_canonical_probability_tendsto d hd r hr K hK D.nonpolar E hE hcapE
      D.probability_tendsto
    exact h.congr' (Eventually.of_forall (fun j => (hProbEq j).symm))
  · have h := positiveHomothety_canonical_charge_tendsto d hd r hr K hK D.nonpolar E hE hcapE
      D.charge_tendsto
    exact h.congr' (Eventually.of_forall (fun j => (hChargeEq j).symm))
  · have h := positiveHomothety_canonical_energy_tendsto d hd r hr K hK D.nonpolar E hE hcapE
      D.capacity_tendsto
    exact h.congr' (Eventually.of_forall (fun j =>
      congrArg (fun ν : ProbabilityMeasure (GridSpace d) => newtonianEnergy d (ν : Measure (GridSpace d)))
        (hProbEq j).symm))
  · intro j
    have h := (D.system j).positiveScale_canonical_exactDimensional (r : ℝ) hrp hd (D.nonpolar j)
      (D.dimension j) (D.exact_dimension j).1
    exact ⟨h, h.upperHausdorffDim_eq⟩

end HarmonicMeasure.Approximation
