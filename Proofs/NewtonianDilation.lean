module

public import HarmonicMeasure.BernoulliEnergyKernel
public import ConditionalCylinderSource
public import NewtonianEquilibrium

@[expose] public section


/-!
Scaling of the extended Newtonian kernel and its energy, including the diagonal. The proof uses the product integral in `BernoulliEnergyKernel` and `HarmonicMeasure.BernoulliRieszScaling`.
-/
noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.SelfSimilar
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Potential
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 10
set_option maxRecDepth 4096

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]

theorem weightedRieszEnergy_map_dilation (c : ℝ≥0∞) (q : ℕ) (f : X →ᵈ Y)
    (μ : Measure X) [SFinite μ] :
    weightedRieszEnergy c q (μ.map f)=((Dilation.ratio f : ℝ≥0∞)^q)⁻¹*weightedRieszEnergy c q μ := by
  rw [weightedRieszEnergy_eq,rieszEnergy_map_dilation,weightedRieszEnergy_eq]
  ac_rfl

theorem conditionalCylinderSource_finiteEnergy {I : Type*} [Fintype I]
    [TopologicalSpace I] [DiscreteTopology I] [MeasurableSpace I] [BorelSpace I]
    (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hE : newtonianEnergy d (S.codedMeasure ν)≠(⊤ : ℝ≥0∞))
    (w : List I) (hp : ν (Annular.symbolicCylinder w)≠0) :
    newtonianEnergy d (Annular.conditionalCylinderSource S ν w)≠(⊤ : ℝ≥0∞) := by
  letI : IsProbabilityMeasure (Annular.conditionalCylinderSource S ν w) :=
    Annular.conditionalCylinderSource_probability S ν w hp
  have hr : newtonianEnergy d ((S.codedMeasure ν).restrict (S.attractorCylinder w))≠(⊤ : ℝ≥0∞) :=
    ne_of_lt ((weightedRieszEnergy_mono (newtonianCoefficient d) (d-2) Measure.restrict_le_self).trans_lt
      (lt_top_iff_ne_top.mpr hE))
  have hm : newtonianEnergy d ((Annular.conditionalCylinderSource S ν w).map (S.wordMap w))≠(⊤ : ℝ≥0∞) := by
    rw [Annular.conditionalCylinderSource_pushforward]
    change weightedRieszEnergy (newtonianCoefficient d) (d-2)
      ((ν (Annular.symbolicCylinder w))⁻¹ • (S.codedMeasure ν).restrict (S.attractorCylinder w))≠⊤
    rw [weightedRieszEnergy_smul]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hp)) hr
  change weightedRieszEnergy (newtonianCoefficient d) (d-2)
    ((Annular.conditionalCylinderSource S ν w).map (S.wordMap w))≠⊤ at hm
  rw [weightedRieszEnergy_map_dilation] at hm
  intro htop
  apply hm
  rw [show weightedRieszEnergy (newtonianCoefficient d) (d-2)
    (Annular.conditionalCylinderSource S ν w)=⊤ from htop]
  exact ENNReal.mul_top (ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top ENNReal.coe_ne_top))

end HarmonicMeasure.Potential
