module

public import PalomarIFSCarrierBridges
public import PalomarGeometricDefinitions
public import CanonicalPaperTrimming
public import CanonicalPaperHeatDimension
public import GaussianHeatReflection

@[expose] public section

set_option backward.proofsInPublic true


/-! Literal word heats and paper good regions for the compact IFS data.
The symbolic law is constructed from the actual canonical probability. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.SelfSimilar
open scoped ENNReal NNReal Topology InnerProductSpace
namespace PalomarHarmonic.IFS
variable {d : ℕ} [NeZero d]

def canonicalSymbolic (S : IFS d) (hg : Geometry S 1 2) (hd : 3 ≤ d)
    (hcap : capacity d S.K ≠ 0) : Measure (ℕ → Fin S.card) :=
  (S.ballNative hg).symbolicMeasure (mu d hd S.K S.compact hcap : Measure (E d))

theorem canonicalSymbolic_carried (S : IFS d) (hg : Geometry S 1 2) (hd : 3 ≤ d)
    (hcap : capacity d S.K ≠ 0) :
    (mu d hd S.K S.compact hcap : Measure (E d)) (S.ballNative hg).attractorᶜ = 0 := by
  rw [ballNative_attractor, mu_eq_canonical]
  exact HarmonicMeasure.Potential.canonicalEquilibriumProbability_carried d hd _ _ _

theorem canonicalSymbolic_probability (S : IFS d) (hg : Geometry S 1 2) (hd : 3 ≤ d)
    (hcap : capacity d S.K ≠ 0) : IsProbabilityMeasure (S.canonicalSymbolic hg hd hcap) :=
  (S.ballNative hg).symbolicMeasure_isProbability _ (S.canonicalSymbolic_carried hg hd hcap)

theorem canonicalSymbolic_code (S : IFS d) (hg : Geometry S 1 2) (hd : 3 ≤ d)
    (hcap : capacity d S.K ≠ 0) :
    (S.ballNative hg).codedMeasure (S.canonicalSymbolic hg hd hcap) =
      (mu d hd S.K S.compact hcap : Measure (E d)) :=
  (S.ballNative hg).codedMeasure_symbolicMeasure _ (S.canonicalSymbolic_carried hg hd hcap)

theorem canonicalSymbolic_energy (S : IFS d) (hg : Geometry S 1 2) (hd : 3 ≤ d)
    (hcap : capacity d S.K ≠ 0) :
    HarmonicMeasure.Potential.newtonianEnergy d
      ((S.ballNative hg).codedMeasure (S.canonicalSymbolic hg hd hcap)) =
      (HarmonicMeasure.Potential.newtonianCapacityOn d (S.ballNative hg).attractor)⁻¹ := by
  rw [canonicalSymbolic_code, ballNative_attractor, mu_eq_canonical]
  exact HarmonicMeasure.Potential.canonicalEquilibriumProbability_energy d hd _ _ _

theorem ballNative_cylinder (S : IFS d) (hg : Geometry S 1 2)
    (w : List (Fin S.card)) : (S.ballNative hg).attractorCylinder w = cylinder S w := by
  change (S.ballNative hg).wordMap w '' (S.ballNative hg).attractor = _
  rw [ballNative_attractor]
  congr 1
  exact funext (S.ballNative_wordMap hg w)

theorem wordHeat_eq_native (S : IFS d) (hg : Geometry S 1 2) (hd : 3 ≤ d)
    (hcap : capacity d S.K ≠ 0) (w : List (Fin S.card)) (t : ℝ) :
    wordHeat S (mu d hd S.K S.compact hcap) w t =
      HarmonicMeasure.Annular.normalizedHeatVacancy d (S.ballNative hg)
        (S.canonicalSymbolic hg hd hcap) w t := by
  funext x
  rw [HarmonicMeasure.Annular.normalizedHeatVacancy,
    HarmonicMeasure.Annular.heatConvolution_eq_reflected]
  unfold wordHeat heat
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    dsimp only
    rw [HarmonicMeasure.Annular.normalizedCylinderVacancy,
      canonicalSymbolic_code, ballNative_wordRatio, ballNative_cylinder,
      ballNative_attractor, ballNative_wordMap]
    rw [show (energy d (mu d hd S.K S.compact hcap)).toReal =
        ((HarmonicMeasure.Potential.newtonianCapacityOn d S.K)⁻¹).toReal by
      have h := S.canonicalSymbolic_energy hg hd hcap
      rw [canonicalSymbolic_code, ballNative_attractor] at h
      exact congrArg ENNReal.toReal h]
    rfl

theorem probabilityVacancy_eq_native_root (S : IFS d) (hg : Geometry S 1 2) (hd : 3 ≤ d)
    (hcap : capacity d S.K ≠ 0) (t : ℝ) :
    probabilityVacancy d (mu d hd S.K S.compact hcap) t =
      HarmonicMeasure.Annular.normalizedHeatVacancy d (S.ballNative hg)
        (S.canonicalSymbolic hg hd hcap) [] t := by
  letI : IsProbabilityMeasure (S.canonicalSymbolic hg hd hcap) :=
    S.canonicalSymbolic_probability hg hd hcap
  funext x
  rw [HarmonicMeasure.Annular.normalizedHeatVacancy,
    HarmonicMeasure.Annular.heatConvolution_eq_reflected]
  unfold probabilityVacancy heat
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    dsimp only
    rw [HarmonicMeasure.Annular.actual_Uw_root,
      canonicalSymbolic_code, ballNative_attractor]
    rw [show (energy d (mu d hd S.K S.compact hcap)).toReal =
        ((HarmonicMeasure.Potential.newtonianCapacityOn d S.K)⁻¹).toReal by
      have h := S.canonicalSymbolic_energy hg hd hcap
      rw [canonicalSymbolic_code, ballNative_attractor] at h
      exact congrArg ENNReal.toReal h]
    rfl

end PalomarHarmonic.IFS
