module

public import NewtonianUniformSphere
public import NewtonianMixedEnergy
public import BrownianHittingProbability

@[expose] public section


/-! Genuine canonical exterior barriers from the actual Brownian hitting
law and Tonelli symmetry. Reuses the independently checked sphere and
Brownian potential proofs; no hitting or barrier comparison is assumed. -/
noncomputable section
open Filter Set MeasureTheory Metric
open HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Potential
open HarmonicMeasure.Heat
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

theorem actual_canonical_potential_le_barrier (d : ℕ) (hd : 3≤d)
    (K : Set (Euclidean d)) (hK : IsCompact K) (σ : Measure (Euclidean d)) [IsFiniteMeasure σ]
    (hBarrier : ∀ y∈K,newtonianPotential d σ y=1) (x : Euclidean d) (hx : x∉K) :
    newtonianPotential d (canonicalCapacitaryMeasure d hd K hK) x≤newtonianPotential d σ x := by
  let ν := brownianExitLaw d Kᶜ hK.isClosed.isOpen_compl x
  have hFrontier : frontier Kᶜ⊆K := by
    rw [frontier_compl]
    exact frontier_subset_closure.trans hK.isClosed.closure_eq.subset
  have hνK : ν Kᶜ=0 := measure_mono_null (compl_subset_compl.mpr hFrontier)
    (brownianExitLaw_compl_frontier d Kᶜ hK.isClosed.isOpen_compl hx)
  have hOne : newtonianMixedEnergy d ν σ=ν univ := by
    unfold newtonianMixedEnergy
    calc
      (∫⁻ y,newtonianPotential d σ y ∂ν)=∫⁻ _y,(1 : ℝ≥0∞) ∂ν := by
        apply lintegral_congr_ae
        filter_upwards [show ∀ᵐ y ∂ν,y∈K from ae_iff.mpr hνK] with y hy
        exact hBarrier y hy
      _=ν univ := by rw [lintegral_const,one_mul]
  rw [←brownianExitLaw_mass_eq_canonical_potential d hd K hK hx]
  change ν univ≤newtonianPotential d σ x
  rw [←hOne,newtonianMixedEnergy_symm]
  unfold newtonianMixedEnergy newtonianPotential
  apply lintegral_mono
  intro y
  exact (newtonianPotential_brownianExitLaw_le_kernel d hd Kᶜ hK.isClosed.isOpen_compl x y).trans_eq
    (newtonianKernel_symm d y x)

theorem canonical_sphere_real_potential_outer (d : ℕ) (hd : 3≤d)
    (R : ℝ) (hR : 0<R) (x : Euclidean d) (hx : R<‖x‖) :
    (newtonianPotential d (canonicalCapacitaryMeasure d hd (sphere (0 : Euclidean d) R)
      (isCompact_sphere _ _)) x).toReal=R^(d-2)/‖x‖^(d-2) := by
  have hCharge : canonicalCapacitaryMeasure d hd (sphere (0 : Euclidean d) R) (isCompact_sphere _ _)=
      newtonianCapacityOn d (sphere (0 : Euclidean d) R) •uniformSphereMeasure d (by omega) R := by
    rw [canonicalCapacitaryMeasure_eq_capacity_smul_probability d hd _ _ (newtonianCapacityOn_sphere_ne_zero d hd hR),
      ←uniformSphereProbability_eq_canonical d hd hR]
    rfl
  rw [hCharge,newtonianPotential_smul,uniformSphere_potential_outer d hd hR x hx,
    newtonianCapacityOn_sphere d hd hR,newtonianSphereLevel,newtonianKernel_eq]
  simp only [sub_zero,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hR.le,ENNReal.toReal_ofReal (norm_nonneg x)]
  have hc : 0<(newtonianCoefficient d).toReal :=
    ENNReal.toReal_pos (newtonianCoefficient_pos d).ne' (newtonianCoefficient_ne_top d hd)
  field_simp [hc.ne',hR.ne',(hR.trans hx).ne'] <;> ring

end HarmonicMeasure.Potential
