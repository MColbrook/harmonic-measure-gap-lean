module

public import BrownianRestartNull
public import NewtonianSphereTranslate

@[expose] public section


/-! Actual Brownian exit from a ball, started at its centre, is the ordinary
surface-uniform probability. Finite exit, potential domination and genuine
minimum-energy uniqueness prove this; rotation invariance of path laws is
not supplied as a premise.
-/

noncomputable section
open Set Filter MeasureTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ENNReal NNReal

namespace HarmonicMeasure.Heat
open MarkovProcess.ContinuousPath

theorem brownian_ball_center_exit_ae_finite (d : ℕ) (hd : 1 ≤ d)
    (c : Ambient d) {R : ℝ} (hR : 0 < R) (x : Ambient d) :
    ∀ᵐ omega ∂MarkovProcess.brownianMotionE x, exitTime (ball c R) omega < ⊤ := by
  let S : ℝ := ‖c‖ + R + 1
  have hS : 0 < S := by dsimp [S]; positivity
  have hsub : ball c R ⊆ ball (0 : Ambient d) S := by
    intro y hy
    have hn : ‖y-c‖ < R := by simpa only [mem_ball, dist_eq_norm] using hy
    have ht := norm_add_le (y-c) c
    rw [sub_add_cancel] at ht
    rw [mem_ball, dist_zero_right]
    dsimp [S]
    linarith
  filter_upwards [brownian_ball_exit_ae_finite d hd hS x] with omega hfin
  exact (exitTime_mono_set d hsub omega).trans_lt hfin

theorem brownian_ball_center_exit_mass_one (d : ℕ) (hd : 1 ≤ d)
    (c : Ambient d) {R : ℝ} (hR : 0 < R) (x : Ambient d) :
    brownianExitLaw d (ball c R) isOpen_ball x univ = 1 := by
  rw [brownianExitLaw, MarkovProcess.SubMarkovKernelSemigroup.IsConservative.exitLaw_apply_univ]
  have ha := brownian_ball_center_exit_ae_finite d hd c hR x
  have he : {omega | exitTime (ball c R) omega < ⊤} =ᵐ[MarkovProcess.brownianMotionE x] univ := by
    filter_upwards [ha] with omega homega
    simp only [homega, mem_univ]
  exact (measure_congr he).trans measure_univ

theorem brownian_ball_center_exit_carried_sphere (d : ℕ) (c : Ambient d) {R : ℝ} (hR : 0 < R) :
    brownianExitLaw d (ball c R) isOpen_ball c (sphere c R)ᶜ = 0 :=
  measure_mono_null (compl_subset_compl.mpr frontier_ball_subset_sphere)
    (brownianExitLaw_compl_frontier d (ball c R) isOpen_ball (mem_ball_self hR))

def ballCenterExitProbability (d : ℕ) (hd : 1 ≤ d) (c : Ambient d) (R : ℝ) (hR : 0 < R) :
    ProbabilityMeasure (Ambient d) :=
  ⟨brownianExitLaw d (ball c R) isOpen_ball c,
    ⟨brownian_ball_center_exit_mass_one d hd c hR c⟩⟩

theorem ballCenterExitProbability_energy_le (d : ℕ) (hd : 3 ≤ d)
    (c : Ambient d) {R : ℝ} (hR : 0 < R) :
    newtonianEnergy d (ballCenterExitProbability d (by omega) c R hR : Measure (Ambient d)) ≤
      newtonianSphereLevel d R := by
  let ν := ballCenterExitProbability d (by omega) c R hR
  have hs : (ν : Measure (Ambient d)) (sphere c R)ᶜ = 0 :=
    brownian_ball_center_exit_carried_sphere d c hR
  rw [newtonianEnergy_eq_lintegral_potential]
  calc
    _ ≤ ∫⁻ _y, newtonianSphereLevel d R ∂(ν : Measure (Ambient d)) := by
      apply lintegral_mono_ae
      filter_upwards [show ∀ᵐ y ∂(ν : Measure (Ambient d)), y ∈ sphere c R from ae_iff.mpr hs]
        with y hy
      have h := newtonianPotential_brownianExitLaw_le_kernel d hd (ball c R) isOpen_ball c y
      have hn : ‖y-c‖ = R := by simpa only [mem_sphere, dist_eq_norm] using hy
      simpa only [ν, ballCenterExitProbability, ProbabilityMeasure.coe_mk,
        newtonianKernel_eq, hn, newtonianSphereLevel] using h
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

theorem ballCenterExitProbability_eq_uniform (d : ℕ) (hd : 3 ≤ d)
    (c : Ambient d) {R : ℝ} (hR : 0 < R) :
    ballCenterExitProbability d (by omega) c R hR = translatedUniformSphereProbability d (by omega) c R := by
  have hcap : newtonianCapacityOn d (sphere c R) ≠ 0 := by
    rw [newtonianCapacityOn_sphere_center d hd c hR]
    exact ENNReal.inv_ne_zero.mpr (newtonianSphereLevel_ne_top d hd hR)
  obtain ⟨π, _hπ, huniq⟩ := existsUnique_newtonian_equilibrium_probability d hd
    (sphere c R) (isCompact_sphere _ _) hcap
  have hs : (ballCenterExitProbability d (by omega) c R hR : Measure (Ambient d)) (sphere c R)ᶜ = 0 :=
    brownian_ball_center_exit_carried_sphere d c hR
  have hi : newtonianEnergy d (ballCenterExitProbability d (by omega) c R hR : Measure (Ambient d)) =
      (newtonianCapacityOn d (sphere c R))⁻¹ := by
    apply le_antisymm
    · simpa only [newtonianCapacityOn_sphere_center d hd c hR, inv_inv] using
        ballCenterExitProbability_energy_le d hd c hR
    · exact newtonianMinimum_le_energy_of_supported d (sphere c R) isClosed_sphere.measurableSet _ hs
  have hb := huniq (ballCenterExitProbability d (by omega) c R hR) ⟨hs,hi⟩
  have hu := huniq (translatedUniformSphereProbability d (by omega) c R)
    ⟨translatedUniformSphereMeasure_carried d (by omega) c hR, by
      change newtonianEnergy d (translatedUniformSphereMeasure d (by omega) c R) = _
      rw [translatedUniformSphere_energy d hd c hR, newtonianCapacityOn_sphere_center d hd c hR, inv_inv]⟩
  exact hb.trans hu.symm


end HarmonicMeasure.Heat
