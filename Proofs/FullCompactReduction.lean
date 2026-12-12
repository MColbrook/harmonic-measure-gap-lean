module

public import NormalizedCompactGlobalReduction
public import NewtonianSphere

@[expose] public section


/-! Full compact reduction with exactly the manuscript's real-s premise.
Nonnegativity of s follows from the actual nonpolar unit sphere, rather than
being an extra assumption. Actual exterior Brownian absolute continuity and
compact localization are discharged by the previously checked reduction. -/
noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory
open HarmonicMeasure.Potential
open scoped NNReal ENNReal
namespace HarmonicMeasure.Paper

theorem dimensionSup_le_of_canonical_compact_bound
    (d : ℕ) (hd : 3 ≤ d) (s : ℝ)
    (hCompact : ∀ (K : Set (Euclidean d)) (hK : IsCompact K)
      (hcap : newtonianCapacityOn d K ≠ 0),
      (upperHausdorffDim (canonicalEquilibriumProbability d hd K hK hcap : Measure (Euclidean d))).toReal ≤ s) :
    HarmonicMeasure.Analytic.dimensionSup d ≤ s := by
  letI : NeZero d := ⟨by omega⟩
  have hs : 0 ≤ s := ENNReal.toReal_nonneg.trans
    (hCompact (sphere (0 : Euclidean d) 1) (isCompact_sphere _ _)
      (newtonianCapacityOn_sphere_ne_zero d hd (by norm_num)))
  apply dimensionSup_le_of_normalized_compact_bound d hd s hs
  intro K hK hcap _hQuarter
  have h := hCompact K hK hcap
  calc
    _ = ENNReal.ofReal (upperHausdorffDim
        (canonicalEquilibriumProbability d hd K hK hcap : Measure (Euclidean d))).toReal :=
      (ENNReal.ofReal_toReal (upperHausdorffDim_euclidean_ne_top d _)).symm
    _ ≤ ENNReal.ofReal s := ENNReal.ofReal_le_ofReal h

end HarmonicMeasure.Paper
