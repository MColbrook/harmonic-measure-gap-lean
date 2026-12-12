module

public import BrownianDimensionReduction
public import EquilibriumDimensionBound
public import BrownianExteriorAC
public import NativeSemanticBridge

@[expose] public section


/-! Manuscript Theorem1.1 for the literal supremum over all proper open
connected domains, all interior poles and all nonzero actual Brownian exit
laws. Compact equilibrium entropy bounds and genuine exterior absolute
continuity discharge both premises of the measure/dimension reduction. -/
noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped ENNReal
namespace HarmonicMeasure.Paper

theorem uniform_dimension_bound (d : ℕ) (hd : 3≤d) :
    HarmonicMeasure.Analytic.dimensionSup d≤(d : ℝ)-2/3 := by
  have hdR : (3 : ℝ)≤d := by exact_mod_cast hd
  apply HarmonicMeasure.Analytic.dimensionSup_le_of_compact_hitting_ac d hd ((d : ℝ)-2/3) (by linarith)
  · intro K hK hcap
    exact HarmonicMeasure.Heat.canonical_capacitary_upperHausdorffDim_le d hd K hK (pos_iff_ne_zero.mpr hcap)
  · intro K hK x c r hsub hx hr _hcap
    exact HarmonicMeasure.Heat.brownianExitLaw_absolutelyContinuous_canonical_of_outside_ball
      d hd K hK x c r hsub hx hr

theorem uniform_bourgain_constant (d : ℕ) (hd : 3≤d) :
    (2/3 : ℝ)≤HarmonicMeasure.Analytic.bourgainConstant d := by
  have h := uniform_dimension_bound d hd
  unfold HarmonicMeasure.Analytic.bourgainConstant
  linarith only [h]

theorem harmonic_measure_dimension_bound (d : ℕ) (hd : 3≤d)
    (U : HarmonicMeasure.Analytic.ProperDomain d) (x : Ambient d) (hx : x∈U.carrier)
    (hNonzero : HarmonicMeasure.Analytic.harmonicMeasure U.carrier U.isOpen x≠0) :
    (upperHausdorffDim (HarmonicMeasure.Analytic.harmonicMeasure U.carrier U.isOpen x)).toReal≤
      (d : ℝ)-2/3 :=
  (HarmonicMeasure.Analytic.harmonic_dimension_le_sup U x hx hNonzero).trans (uniform_dimension_bound d hd)

end HarmonicMeasure.Paper
