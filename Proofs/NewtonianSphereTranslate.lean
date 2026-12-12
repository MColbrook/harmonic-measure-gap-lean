module

public import TranslatedUniformSphere

@[expose] public section


/-! Actual translation of sphere capacity and its ordinary equilibrium
probability. The proof transports real measures by genuine isometries;
no invariance of Brownian paths or desired equilibrium property is assumed.
-/

noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal

namespace HarmonicMeasure.Potential

theorem newtonianCapacityOn_sphere_translate (d : ℕ) (c : Euclidean d) (R : ℝ) :
    newtonianCapacityOn d (sphere c R) = newtonianCapacityOn d (sphere (0 : Euclidean d) R) := by
  let f : sphere (0 : Euclidean d) R → sphere c R := fun y => ⟨c+y.val, by
    change dist (c+y.val) c = R
    simpa only [dist_eq_norm, add_sub_cancel_left] using mem_sphere_zero_iff_norm.mp y.2⟩
  let g : sphere c R → sphere (0 : Euclidean d) R := fun y => ⟨y.val-c, by
    apply mem_sphere_zero_iff_norm.mpr
    simpa only [mem_sphere, dist_eq_norm] using y.2⟩
  have hf : Isometry f := by
    apply isometry_iff_dist_eq.mpr
    intro a b
    change dist (c+a.val) (c+b.val) = dist a.val b.val
    simp only [dist_add_left]
  have hg : Isometry g := by
    apply isometry_iff_dist_eq.mpr
    intro a b
    change dist (a.val-c) (b.val-c) = dist a.val b.val
    simp only [dist_sub_right]
  exact le_antisymm
    (weightedRieszCapacity_mono_isometry (newtonianCoefficient d) (d-2) g hg)
    (weightedRieszCapacity_mono_isometry (newtonianCoefficient d) (d-2) f hf)

theorem newtonianCapacityOn_sphere_center (d : ℕ) (hd : 3 ≤ d) (c : Euclidean d)
    {R : ℝ} (hR : 0 < R) :
    newtonianCapacityOn d (sphere c R) = (newtonianSphereLevel d R)⁻¹ := by
  rw [newtonianCapacityOn_sphere_translate, newtonianCapacityOn_sphere d hd hR]

theorem translatedUniformSphere_energy (d : ℕ) (hd : 3 ≤ d) (c : Euclidean d)
    {R : ℝ} (hR : 0 < R) :
    newtonianEnergy d (translatedUniformSphereMeasure d (by omega) c R) = newtonianSphereLevel d R := by
  rw [translatedUniformSphereMeasure_eq_map]
  have hf : Isometry (fun z : Euclidean d => c+z) := by
    apply isometry_iff_dist_eq.mpr
    intro a b
    simp only [dist_add_left]
  calc
    _ = newtonianEnergy d (uniformSphereMeasure d (by omega) R) :=
      weightedRieszEnergy_map_isometry (newtonianCoefficient d) (d-2) _ hf _
    _ = _ := by rw [uniformSphere_energy_eq d hd hR, newtonianCapacityOn_sphere d hd hR, inv_inv]

theorem translatedUniformSphereProbability_eq_canonical (d : ℕ) (hd : 3 ≤ d)
    (c : Euclidean d) {R : ℝ} (hR : 0 < R)
    (hcap : newtonianCapacityOn d (sphere c R) ≠ 0) :
    translatedUniformSphereProbability d (by omega) c R =
      canonicalEquilibriumProbability d hd (sphere c R) (isCompact_sphere _ _) hcap := by
  obtain ⟨π, _hπ, huniq⟩ := existsUnique_newtonian_equilibrium_probability d hd
    (sphere c R) (isCompact_sphere _ _) hcap
  have hu := huniq (translatedUniformSphereProbability d (by omega) c R)
    ⟨translatedUniformSphereMeasure_carried d (by omega) c hR, by
      change newtonianEnergy d (translatedUniformSphereMeasure d (by omega) c R) = _
      rw [translatedUniformSphere_energy d hd c hR, newtonianCapacityOn_sphere_center d hd c hR, inv_inv]⟩
  have hc := huniq (canonicalEquilibriumProbability d hd (sphere c R) (isCompact_sphere _ _) hcap)
    ⟨canonicalEquilibriumProbability_carried d hd _ _ _, canonicalEquilibriumProbability_energy d hd _ _ _⟩
  exact hu.trans hc.symm


end HarmonicMeasure.Potential
