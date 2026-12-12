module

public import AnnularVacancyNormalization

@[expose] public section


/-! Exact cancellation of the interior cylinder source in the literal
manuscript H_w=U_w+Phi*mu_w. Extended values are controlled before taking
real parts. No local harmonicity or desired normalization is assumed. -/
noncomputable section
open Filter Set MeasureTheory
open HarmonicMeasure.SelfSimilar
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Potential
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10

theorem newtonianPotential_mono_measure (d : ℕ) {μ ν : Measure (Euclidean d)}
    (h : μ≤ν) (x : Euclidean d) : newtonianPotential d μ x≤newtonianPotential d ν x :=
  lintegral_mono' h le_rfl

theorem newtonianPotential_restrict_add_compl (d : ℕ) (μ : Measure (Euclidean d))
    (A : Set (Euclidean d)) (hA : MeasurableSet A) (x : Euclidean d) :
    newtonianPotential d μ x=newtonianPotential d (μ.restrict A) x+
      newtonianPotential d (μ.restrict Aᶜ) x := by
  unfold newtonianPotential
  rw [←lintegral_add_measure,Measure.restrict_add_restrict_compl hA]

end HarmonicMeasure.Potential
namespace HarmonicMeasure.Annular
open Potential
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10

variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]
variable (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))

theorem conditionalCylinderSource_potential_identity (hd : 3≤d)
    (ν : Measure (ℕ → I)) (w : List I) (y : Euclidean d) :
    newtonianPotential d (conditionalCylinderSource S ν w) y=
      (S.wordRatio w : ℝ≥0∞)^(d-2)*(ν (symbolicCylinder w))⁻¹*
        newtonianPotential d ((S.codedMeasure ν).restrict (S.attractorCylinder w)) (S.wordMap w y) := by
  have he := newtonianPotential_map_dilation d hd (S.wordMap w) (conditionalCylinderSource S ν w) y
  rw [conditionalCylinderSource_pushforward,newtonianPotential_smul,S.wordMap_ratio] at he
  have hr₀ : (S.wordRatio w : ℝ≥0∞)^(d-2)≠0 := by
    apply pow_ne_zero _
    rw [←S.wordMap_ratio]
    exact_mod_cast Dilation.ratio_ne_zero (S.wordMap w)
  have hrT : (S.wordRatio w : ℝ≥0∞)^(d-2)≠⊤ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  calc
    newtonianPotential d (conditionalCylinderSource S ν w) y=
        (S.wordRatio w : ℝ≥0∞)^(d-2)*
          ((S.wordRatio w : ℝ≥0∞)^(d-2))⁻¹*newtonianPotential d (conditionalCylinderSource S ν w) y := by
      rw [ENNReal.mul_inv_cancel hr₀ hrT,one_mul]
    _=(S.wordRatio w : ℝ≥0∞)^(d-2)*((ν (symbolicCylinder w))⁻¹*
        newtonianPotential d ((S.codedMeasure ν).restrict (S.attractorCylinder w)) (S.wordMap w y)) := by
      rw [mul_assoc,←he]
    _=_ := by ac_rfl

theorem conditionalCylinderSource_real_potential_identity (hd : 3≤d)
    (ν : Measure (ℕ → I)) (w : List I) (y : Euclidean d) :
    (newtonianPotential d (conditionalCylinderSource S ν w) y).toReal=
      ((S.wordRatio w : ℝ)^(d-2)/(S.codedMeasure ν).real (S.attractorCylinder w))*
        (newtonianPotential d ((S.codedMeasure ν).restrict (S.attractorCylinder w)) (S.wordMap w y)).toReal := by
  rw [conditionalCylinderSource_potential_identity d S hd ν w y]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.coe_toReal,ENNReal.toReal_inv]
  rw [actual_cylinder_mass_eq_prefix S ν w]
  rfl

theorem normalizedCylinderHarmonicCandidate_exterior (hd : 3≤d)
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (w : List I) (y : Euclidean d) :
    normalizedCylinderHarmonicCandidate d S ν w y=
      ((S.wordRatio w : ℝ)^(d-2)/(S.codedMeasure ν).real (S.attractorCylinder w))*
        (((newtonianCapacityOn d S.attractor)⁻¹).toReal-
          (newtonianPotential d ((S.codedMeasure ν).restrict ((S.attractorCylinder w)ᶜ))
            (S.wordMap w y)).toReal) := by
  let π : ProbabilityMeasure (Euclidean d) := ⟨S.codedMeasure ν,inferInstance⟩
  have hU := minimizing_probability_potential_upper d hd S.attractor S.attractor_compact hcap π
    (S.codedMeasure_carried_by_attractor ν) hE (S.wordMap w y)
  have hfin : newtonianPotential d (S.codedMeasure ν) (S.wordMap w y)≠⊤ :=
    ne_of_lt (hU.trans_lt (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hcap)))
  have hi : newtonianPotential d ((S.codedMeasure ν).restrict (S.attractorCylinder w)) (S.wordMap w y)≠⊤ :=
    ne_of_lt ((newtonianPotential_mono_measure d Measure.restrict_le_self _).trans_lt (lt_top_iff_ne_top.mpr hfin))
  have ho : newtonianPotential d ((S.codedMeasure ν).restrict ((S.attractorCylinder w)ᶜ)) (S.wordMap w y)≠⊤ :=
    ne_of_lt ((newtonianPotential_mono_measure d Measure.restrict_le_self _).trans_lt (lt_top_iff_ne_top.mpr hfin))
  have hadd := congrArg ENNReal.toReal (newtonianPotential_restrict_add_compl d (S.codedMeasure ν)
    (S.attractorCylinder w) (S.attractorCylinder_compact w).measurableSet (S.wordMap w y))
  rw [ENNReal.toReal_add hi ho] at hadd
  unfold normalizedCylinderHarmonicCandidate normalizedCylinderVacancy
  rw [conditionalCylinderSource_real_potential_identity d S hd ν w y,hadd]
  ring

end HarmonicMeasure.Annular
