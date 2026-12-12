module

public import HarmonicMeasureAnalytic.DomainExamples
public import HarmonicMeasureAnalytic.GrowthLocalization
public import BrownianPotentialExcessive

@[expose] public section


/-!
Identification of the Euclidean Brownian exit law and its dimension supremum in the two presentations used in the proof.
-/
noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.Reduction
open scoped ENNReal
namespace HarmonicMeasure.Heat

theorem native_harmonicMeasure_eq_brownianExitLaw (d : ℕ)
    (U : Set (Ambient d)) (hU : IsOpen U) (x : Ambient d) :
    HarmonicMeasure.Analytic.harmonicMeasure U hU x=brownianExitLaw d U hU x := rfl

theorem dimensionSupENNReal_eq_actual_brownian_supremum (d : ℕ) :
    HarmonicMeasure.Analytic.dimensionSupENNReal d=
      ⨆ U : HarmonicMeasure.Analytic.ProperDomain d,⨆ x : Ambient d,⨆ (_hx : x∈U.carrier),
        ⨆ (_hμ : brownianExitLaw d U.carrier U.isOpen x≠0),
          upperHausdorffDim (brownianExitLaw d U.carrier U.isOpen x) := rfl

end HarmonicMeasure.Heat
