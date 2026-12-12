module

public import AnnularEquilibriumNormalization
public import NewtonianDilation

@[expose] public section


/-! Literal manuscript U_w and H_w, with genuine nonnegativity and the
actual integral normalization derived from equilibrium contact against
finite-energy measures. No harmonicity/normalization conclusion is an input.
The local harmonicity of H_w is a separate geometric source-localization step. -/
noncomputable section
open Filter Set MeasureTheory
open HarmonicMeasure.SelfSimilar
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Annular
open Potential
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10

variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]
variable (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))

def normalizedCylinderVacancy (ν : Measure (ℕ → I)) (w : List I) (y : Euclidean d) : ℝ :=
  ((S.wordRatio w : ℝ)^(d-2)/(S.codedMeasure ν).real (S.attractorCylinder w))*
    (((newtonianCapacityOn d S.attractor)⁻¹).toReal-
      (newtonianPotential d (S.codedMeasure ν) (S.wordMap w y)).toReal)

def normalizedCylinderHarmonicCandidate (ν : Measure (ℕ → I)) (w : List I) (y : Euclidean d) : ℝ :=
  normalizedCylinderVacancy d S ν w y+
    (newtonianPotential d (conditionalCylinderSource S ν w) y).toReal

theorem wordMap_attractor_into (w : List I) : MapsTo (S.wordMap w) S.attractor S.attractor := by
  rintro y ⟨x,rfl⟩
  exact ⟨SimilaritySystem.prefixWord w x,S.coding_prefixWord w x⟩

theorem wordMap_codedMeasure_carried (ν : Measure (ℕ → I)) (w : List I) :
    ((S.codedMeasure ν).map (S.wordMap w)) S.attractorᶜ=0 := by
  have hw := (Dilation.lipschitzWith (f := S.wordMap w)).continuous.measurable
  rw [Measure.map_apply hw S.attractor_compact.measurableSet.compl]
  apply measure_mono_null _ (S.codedMeasure_carried_by_attractor ν)
  intro x hx hxK
  exact hx (wordMap_attractor_into d S w hxK)

theorem wordMap_codedMeasure_finiteEnergy (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hE : newtonianEnergy d (S.codedMeasure ν)≠(⊤ : ℝ≥0∞)) (w : List I) :
    newtonianEnergy d ((S.codedMeasure ν).map (S.wordMap w))≠(⊤ : ℝ≥0∞) := by
  change weightedRieszEnergy (newtonianCoefficient d) (d-2)
    ((S.codedMeasure ν).map (S.wordMap w))≠⊤
  rw [weightedRieszEnergy_map_dilation]
  exact ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.mpr (pow_ne_zero _ (by exact_mod_cast Dilation.ratio_ne_zero (S.wordMap w)))) hE

theorem normalizedCylinderVacancy_nonnegative (hd : 3≤d)
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (w : List I) (y : Euclidean d) : 0≤normalizedCylinderVacancy d S ν w y := by
  let π : ProbabilityMeasure (Euclidean d) := ⟨S.codedMeasure ν,inferInstance⟩
  have hU := minimizing_probability_potential_upper d hd S.attractor S.attractor_compact hcap π
    (S.codedMeasure_carried_by_attractor ν) hE (S.wordMap w y)
  have hI : (newtonianCapacityOn d S.attractor)⁻¹≠(⊤ : ℝ≥0∞) := ENNReal.inv_ne_top.mpr hcap
  have hreal := ENNReal.toReal_mono hI hU
  unfold normalizedCylinderVacancy
  exact mul_nonneg (div_nonneg (pow_nonneg (NNReal.coe_nonneg _) _) (measureReal_nonneg))
    (sub_nonneg.mpr hreal)

theorem normalizedCylinderVacancy_zero_ae (hd : 3≤d)
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (w : List I) : normalizedCylinderVacancy d S ν w=ᵐ[S.codedMeasure ν] 0 := by
  let π : ProbabilityMeasure (Euclidean d) := ⟨S.codedMeasure ν,inferInstance⟩
  have hIfin : newtonianEnergy d (S.codedMeasure ν)≠(⊤ : ℝ≥0∞) := by
    rw [hE];exact ENNReal.inv_ne_top.mpr hcap
  have hc := minimizing_probability_contact_against_finiteEnergy d hd S.attractor
    S.attractor_compact hcap π (S.codedMeasure_carried_by_attractor ν) hE
    ((S.codedMeasure ν).map (S.wordMap w)) (wordMap_codedMeasure_carried d S ν w)
    (wordMap_codedMeasure_finiteEnergy d S ν hIfin w)
  have hz := ae_of_ae_map ((Dilation.lipschitzWith (f := S.wordMap w)).continuous.measurable.aemeasurable) hc
  filter_upwards [hz] with y hy
  change newtonianPotential d (S.codedMeasure ν) (S.wordMap w y)=(newtonianCapacityOn d S.attractor)⁻¹ at hy
  simp only [normalizedCylinderVacancy,hy,sub_self,mul_zero,Pi.zero_apply]

theorem normalizedCylinderHarmonicCandidate_integral (hd : 3≤d)
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (w : List I) (hp : ν (symbolicCylinder w)≠0) :
    Integrable (normalizedCylinderHarmonicCandidate d S ν w) (S.codedMeasure ν) ∧
      (∫ y,normalizedCylinderHarmonicCandidate d S ν w y ∂(S.codedMeasure ν))=
        ((newtonianCapacityOn d S.attractor)⁻¹).toReal := by
  let π : ProbabilityMeasure (Euclidean d) := ⟨S.codedMeasure ν,inferInstance⟩
  let σ : ProbabilityMeasure (Euclidean d) :=
    ⟨conditionalCylinderSource S ν w,conditionalCylinderSource_probability S ν w hp⟩
  have hIfin : newtonianEnergy d (S.codedMeasure ν)≠(⊤ : ℝ≥0∞) := by
    rw [hE];exact ENNReal.inv_ne_top.mpr hcap
  have hσfin := conditionalCylinderSource_finiteEnergy d S ν hIfin w hp
  obtain ⟨hi,hint⟩ := minimizing_probability_mixed_integral d hd S.attractor
    S.attractor_compact hcap π σ (S.codedMeasure_carried_by_attractor ν) hE
    (conditionalCylinderSource_carried S ν w) hσfin
  change Integrable (fun x => (newtonianPotential d (conditionalCylinderSource S ν w) x).toReal)
    (S.codedMeasure ν) at hi
  change (∫ x,(newtonianPotential d (conditionalCylinderSource S ν w) x).toReal ∂(S.codedMeasure ν))=
    ((newtonianCapacityOn d S.attractor)⁻¹).toReal at hint
  have hz := normalizedCylinderVacancy_zero_ae d S hd ν hcap hE w
  have hzi : Integrable (normalizedCylinderVacancy d S ν w) (S.codedMeasure ν) :=
    (integrable_const (0 : ℝ) : Integrable (fun _ : Euclidean d => (0 : ℝ)) (S.codedMeasure ν)).congr hz.symm
  refine ⟨hzi.add hi,?_⟩
  change (∫ y,normalizedCylinderVacancy d S ν w y+
    (newtonianPotential d (conditionalCylinderSource S ν w) y).toReal ∂(S.codedMeasure ν))=_
  rw [integral_add hzi hi,integral_eq_zero_of_ae hz,zero_add]
  exact hint


theorem normalizedCylinderHarmonicCandidate_nonnegative (hd : 3≤d)
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (w : List I) (y : Euclidean d) : 0≤normalizedCylinderHarmonicCandidate d S ν w y :=
  add_nonneg (normalizedCylinderVacancy_nonnegative d S hd ν hcap hE w y) ENNReal.toReal_nonneg

end HarmonicMeasure.Annular

