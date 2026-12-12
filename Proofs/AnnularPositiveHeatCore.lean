module

public import AnnularHeatIntegrability
public import PolynomialHeatSmooth

@[expose] public section


/-! Each actual normalized vacancy is globally bounded by its own finite
normalization constant. Its positive-time heat function is genuinely C3;
no adjacent-cylinder lower bound is needed for this fixed-word result. -/
noncomputable section
open Filter Set MeasureTheory Metric
open HarmonicMeasure.SelfSimilar
open scoped ENNReal NNReal Topology ContDiff Laplacian
namespace HarmonicMeasure.Annular
open Potential
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]
variable (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))

theorem actual_Uw_fixed_word_global_bound (hd : 3≤d)
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (w : List I) : ∃ C : ℝ,0≤C ∧ ∀ y,‖normalizedCylinderVacancy d S ν w y‖≤C := by
  let a : ℝ := (S.wordRatio w : ℝ)^(d-2)/(S.codedMeasure ν).real (S.attractorCylinder w)
  have ha : 0≤a := div_nonneg (pow_nonneg (NNReal.coe_nonneg _) _) measureReal_nonneg
  refine ⟨a*((newtonianCapacityOn d S.attractor)⁻¹).toReal,mul_nonneg ha ENNReal.toReal_nonneg,?_⟩
  intro y
  rw [Real.norm_eq_abs,abs_of_nonneg (normalizedCylinderVacancy_nonnegative d S hd ν hcap hE w y)]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ ENNReal.toReal_nonneg) ha

theorem actual_normalized_heat_contDiff_three (hd : 3≤d)
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (w : List I) (η : ℝ) (hη : 0<η) :
    ContDiff ℝ 3 (normalizedHeatVacancy d S ν w η) := by
  obtain ⟨C,hC,hbound⟩ := actual_Uw_fixed_word_global_bound d S hd ν hcap hE w
  exact polynomial_heat_contDiff_three d (normalizedCylinderVacancy d S ν w)
    (normalizedCylinderVacancy_measurable d S ν w) 0 C hC (by simpa) η hη

end HarmonicMeasure.Annular
