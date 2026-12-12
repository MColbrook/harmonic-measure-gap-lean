module

public import HomothetyDimensionNormalization
public import BrownianDimensionReduction
public import BrownianExteriorAC
public import NativeSemanticBridge

@[expose] public section


/-! Logical all-domain reduction from a genuine normalized compact canonical
bound. The input bound remains explicit here; the final main theorem applies
this helper after the actual approximation theorem proves that input.
Reuse: actual compact localization, exterior Brownian absolute continuity,
canonical charge normalization, and the proved homothety dimension identity. -/
noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory
open scoped NNReal ENNReal
namespace HarmonicMeasure.Paper
open HarmonicMeasure.Potential

theorem canonical_dimension_bound_of_normalized_bound
    (d : ℕ) [NeZero d] (hd : 3≤d) (s : ℝ)
    (hNorm : ∀(K : Set (Euclidean d)) (hK : IsCompact K) (hcap : newtonianCapacityOn d K≠0),
      K⊆closedBall (0 : Euclidean d) (1/4) →
        upperHausdorffDim (canonicalEquilibriumProbability d hd K hK hcap : Measure (Euclidean d))≤ENNReal.ofReal s)
    (K : Set (Euclidean d)) (hK : IsCompact K) (hcap : newtonianCapacityOn d K≠0) :
    upperHausdorffDim (canonicalEquilibriumProbability d hd K hK hcap : Measure (Euclidean d))≤ENNReal.ofReal s := by
  obtain ⟨r,hr,hcapImage,hQuarter,hDim⟩ := exists_quarter_ball_normalization d hd K hK hcap
  have h := hNorm ((positiveHomothety d 0 r hr) '' K)
    (hK.image (positiveHomothety d 0 r hr).continuous) hcapImage hQuarter
  rwa [hDim] at h

theorem dimensionSup_le_of_normalized_compact_bound
    (d : ℕ) [NeZero d] (hd : 3≤d) (s : ℝ) (hs : 0≤s)
    (hNorm : ∀(K : Set (Euclidean d)) (hK : IsCompact K) (hcap : newtonianCapacityOn d K≠0),
      K⊆closedBall (0 : Euclidean d) (1/4) →
        upperHausdorffDim (canonicalEquilibriumProbability d hd K hK hcap : Measure (Euclidean d))≤ENNReal.ofReal s) :
    HarmonicMeasure.Analytic.dimensionSup d≤s := by
  apply HarmonicMeasure.Analytic.dimensionSup_le_of_compact_hitting_ac d hd s hs
  · intro K hK hcap
    rw [canonicalCapacitaryMeasure_eq_capacity_smul_probability d hd K hK hcap,
      upperHausdorffDim_smul hcap]
    exact canonical_dimension_bound_of_normalized_bound d hd s hNorm K hK hcap
  · intro K hK x c r hSub hx hr _hcap
    exact HarmonicMeasure.Heat.brownianExitLaw_absolutelyContinuous_canonical_of_outside_ball
      d hd K hK x c r hSub hx hr

end HarmonicMeasure.Paper
