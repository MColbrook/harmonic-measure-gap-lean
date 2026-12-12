module

public import AnnularActualBounds

@[expose] public section


/-! Literal ancestor normalization recurrence for the actual U_w. The
positive adjacent mass-ratio condition is the explicit Lemma2.3 input;
no polynomial-growth bound is assumed. The common polynomial bound is a
separate consequence of this recurrence and genuine geometric contraction. -/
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

theorem actual_Uw_root (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν] (y : Euclidean d) :
    normalizedCylinderVacancy d S ν [] y=((newtonianCapacityOn d S.attractor)⁻¹).toReal-
      (newtonianPotential d (S.codedMeasure ν) y).toReal := by
  have hm : (S.codedMeasure ν).real (S.attractorCylinder [])=1 := by
    rw [actual_cylinder_mass_eq_prefix S ν []]
    simp [symbolicCylinder]
  simp [normalizedCylinderVacancy,SimilaritySystem.wordRatio,SimilaritySystem.wordMap,hm]

theorem actual_Uw_parent_identity (ν : Measure (ℕ → I)) (i : I) (w : List I)
    (hp : 0<(S.codedMeasure ν).real (S.attractorCylinder w))
    (hq : 0<(S.codedMeasure ν).real (S.attractorCylinder (i::w))) (y : Euclidean d) :
    normalizedCylinderVacancy d S ν (i::w) y=
      ((Dilation.ratio (S.maps i) : ℝ)^(d-2)*(S.codedMeasure ν).real (S.attractorCylinder w)/
        (S.codedMeasure ν).real (S.attractorCylinder (i::w)))*
          normalizedCylinderVacancy d S ν w (S.maps i y) := by
  unfold normalizedCylinderVacancy
  simp only [SimilaritySystem.wordMap,Dilation.coe_comp,Function.comp_apply,
    SimilaritySystem.wordRatio,List.map_cons,List.prod_cons,NNReal.coe_mul,mul_pow]
  field_simp [hp.ne',hq.ne']
  <;> ring

theorem actual_Uw_parent_le (hd : 3≤d)
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (p : ℝ) (hp : 0<p) (i : I) (w : List I)
    (hw : 0<(S.codedMeasure ν).real (S.attractorCylinder w))
    (hc : 0<(S.codedMeasure ν).real (S.attractorCylinder (i::w)))
    (hlower : p*(S.codedMeasure ν).real (S.attractorCylinder w)≤
      (S.codedMeasure ν).real (S.attractorCylinder (i::w))) (y : Euclidean d) :
    normalizedCylinderVacancy d S ν (i::w) y≤p⁻¹*normalizedCylinderVacancy d S ν w (S.maps i y) := by
  have hr : (Dilation.ratio (S.maps i) : ℝ)^(d-2)≤1 :=
    pow_le_one₀ (NNReal.coe_nonneg _) (by exact_mod_cast (S.contracting i).le)
  have hRatio : (S.codedMeasure ν).real (S.attractorCylinder w)≤
      p⁻¹*(S.codedMeasure ν).real (S.attractorCylinder (i::w)) := by
    have h := (le_div_iff₀ hp).mpr (show (S.codedMeasure ν).real (S.attractorCylinder w)*p≤
      (S.codedMeasure ν).real (S.attractorCylinder (i::w)) by simpa only [mul_comm] using hlower)
    simpa only [div_eq_mul_inv,mul_comm] using h
  have hCoeff : (Dilation.ratio (S.maps i) : ℝ)^(d-2)*(S.codedMeasure ν).real (S.attractorCylinder w)/
      (S.codedMeasure ν).real (S.attractorCylinder (i::w))≤p⁻¹ := by
    apply (div_le_iff₀ hc).mpr
    exact (mul_le_of_le_one_left hw.le hr).trans hRatio
  rw [actual_Uw_parent_identity d S ν i w hw hc y]
  exact mul_le_mul_of_nonneg_right hCoeff
    (normalizedCylinderVacancy_nonnegative d S hd ν hcap hE w (S.maps i y))

theorem actual_Uw_ancestor_le (hd : 3≤d)
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (p : ℝ) (hp : 0<p)
    (hmass : ∀ w : List I,0<(S.codedMeasure ν).real (S.attractorCylinder w))
    (hlower : ∀ i w,p*(S.codedMeasure ν).real (S.attractorCylinder w)≤
      (S.codedMeasure ν).real (S.attractorCylinder (i::w)))
    (u v : List I) (y : Euclidean d) :
    normalizedCylinderVacancy d S ν (u++v) y≤
      (p⁻¹)^u.length*normalizedCylinderVacancy d S ν v (S.wordMap u y) := by
  induction u generalizing y with
  | nil => simp [SimilaritySystem.wordMap]
  | cons i u ih =>
    have hstep := actual_Uw_parent_le d S hd ν hcap hE p hp i (u++v)
      (hmass _) (hmass _) (hlower i _) y
    have hnext := mul_le_mul_of_nonneg_left (ih (S.maps i y)) (inv_nonneg.mpr hp.le)
    apply hstep.trans
    simpa only [List.length_cons,pow_succ,SimilaritySystem.wordMap,Dilation.coe_comp,
      Function.comp_apply,mul_assoc,mul_left_comm,mul_comm] using hnext

end HarmonicMeasure.Annular
