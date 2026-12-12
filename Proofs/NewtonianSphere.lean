module

public import BrownianBallExit
public import BrownianHittingProbability
public import NewtonianCanonicalProbability

@[expose] public section


/-! Genuine canonical Newtonian data for a sphere. Finite Brownian ball exit
and the proved hitting-probability identity give capacitary potential one
inside. The actual kernel at the centre then determines the exact capacity
and the interior potential of the canonical sphere probability. Equality of
this canonical probability with the usual surface-uniform law is separate.
-/

noncomputable section
open Set Filter MeasureTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ENNReal NNReal

namespace HarmonicMeasure.Heat

theorem brownian_hit_sphere_ae_finite (d : ℕ) (hd : 1 ≤ d)
    {R : ℝ} (hR : 0 < R) (x : Ambient d) (hx : x ∈ ball (0 : Ambient d) R) :
    ∀ᵐ omega ∂MarkovProcess.brownianMotionE x,
      MarkovProcess.ContinuousPath.exitTime (sphere (0 : Ambient d) R)ᶜ omega < ⊤ := by
  have hzero : ∀ᵐ omega ∂MarkovProcess.brownianMotionE x, omega 0 = x :=
    MarkovProcess.SubMarkovKernelSemigroup.IsConservative.ae_eval_zero_eq
      MarkovProcess.isConservative_heatSemigroupE MarkovProcess.kolmogorovRegular_heatSemigroupE x
  filter_upwards [brownian_ball_exit_ae_finite d hd hR x, hzero] with omega hfin h0
  have hfront := MarkovProcess.ContinuousPath.coordinate_exitTime_mem_frontier
    (ball (0 : Ambient d) R) isOpen_ball omega (h0 ▸ hx) hfin.ne
  have hs : omega (MarkovProcess.ContinuousPath.exitTime (ball (0 : Ambient d) R) omega).toNNReal ∈
      sphere (0 : Ambient d) R := frontier_ball_subset_sphere hfront
  apply (MarkovProcess.ContinuousPath.exitTime_lt_top_iff (sphere (0 : Ambient d) R)ᶜ omega).mpr
  exact ⟨_, not_not.mpr hs⟩

theorem brownian_hit_sphere_mass_one (d : ℕ) (hd : 1 ≤ d)
    {R : ℝ} (hR : 0 < R) (x : Ambient d) (hx : x ∈ ball (0 : Ambient d) R) :
    brownianExitLaw d (sphere (0 : Ambient d) R)ᶜ isClosed_sphere.isOpen_compl x univ = 1 := by
  rw [brownianExitLaw, MarkovProcess.SubMarkovKernelSemigroup.IsConservative.exitLaw_apply_univ]
  have ha := brownian_hit_sphere_ae_finite d hd hR x hx
  have he : {omega | MarkovProcess.ContinuousPath.exitTime (sphere (0 : Ambient d) R)ᶜ omega < ⊤}
      =ᵐ[MarkovProcess.brownianMotionE x] univ := by
    filter_upwards [ha] with omega homega
    simp only [homega, mem_univ]
  exact (measure_congr he).trans measure_univ

end HarmonicMeasure.Heat
namespace HarmonicMeasure.Potential
open HarmonicMeasure.Heat

def newtonianSphereLevel (d : ℕ) (R : ℝ) : ℝ≥0∞ :=
  newtonianCoefficient d / (ENNReal.ofReal R) ^ (d - 2)

theorem newtonianSphereLevel_ne_top (d : ℕ) (hd : 3 ≤ d) {R : ℝ} (hR : 0 < R) :
    newtonianSphereLevel d R ≠ ⊤ :=
  ENNReal.mul_ne_top (newtonianCoefficient_ne_top d hd)
    (ENNReal.inv_ne_top.mpr (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hR).ne'))

theorem canonical_sphere_potential_one_inside (d : ℕ) (hd : 3 ≤ d) {R : ℝ} (hR : 0 < R)
    (x : Euclidean d) (hx : x ∈ ball (0 : Euclidean d) R) :
    newtonianPotential d (canonicalCapacitaryMeasure d hd (sphere (0 : Euclidean d) R)
      (isCompact_sphere _ _)) x = 1 := by
  have hnot : x ∉ sphere (0 : Euclidean d) R := by
    intro hs
    have hn : ‖x‖ = R := by simpa only [mem_sphere, dist_zero_right] using hs
    have hl : ‖x‖ < R := by simpa only [mem_ball, dist_zero_right] using hx
    linarith
  have hh := brownianExitLaw_mass_eq_canonical_potential d hd (sphere (0 : Euclidean d) R)
    (isCompact_sphere _ _) hnot
  rw [brownian_hit_sphere_mass_one d (by omega) hR x hx] at hh
  exact hh.symm

theorem newtonianCapacityOn_sphere (d : ℕ) (hd : 3 ≤ d) {R : ℝ} (hR : 0 < R) :
    newtonianCapacityOn d (sphere (0 : Euclidean d) R) = (newtonianSphereLevel d R)⁻¹ := by
  let S := sphere (0 : Euclidean d) R
  have hS : IsCompact S := isCompact_sphere _ _
  let μ := canonicalCapacitaryMeasure d hd S hS
  obtain ⟨g, hfinite, _hregular, hs, _hmassEnergy, hmass, _hdata⟩ :=
    canonicalCapacitaryMeasure_source_data d hd S hS
  let _ : IsFiniteMeasure μ := hfinite
  have hcentre : newtonianPotential d μ 0 = newtonianSphereLevel d R * newtonianCapacityOn d S := by
    calc
      _ = ∫⁻ _y, newtonianSphereLevel d R ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [show ∀ᵐ y ∂μ, y ∈ S from ae_iff.mpr hs] with y hy
        have hn : ‖y‖ = R := by simpa only [S, mem_sphere, dist_zero_right] using hy
        rw [newtonianKernel_eq, zero_sub, norm_neg, hn]
        rfl
      _ = _ := by rw [lintegral_const, hmass]
  have hprod : newtonianSphereLevel d R * newtonianCapacityOn d S = 1 := by
    rw [←hcentre]
    exact canonical_sphere_potential_one_inside d hd hR 0 (mem_ball_self hR)
  have hlevel : newtonianSphereLevel d R ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hprod
    exact zero_ne_one hprod
  have hh := congrArg (fun z : ℝ≥0∞ => (newtonianSphereLevel d R)⁻¹ * z) hprod
  rw [←mul_assoc, ENNReal.inv_mul_cancel hlevel (newtonianSphereLevel_ne_top d hd hR),
    one_mul, mul_one] at hh
  exact hh

theorem newtonianCapacityOn_sphere_ne_zero (d : ℕ) (hd : 3 ≤ d) {R : ℝ} (hR : 0 < R) :
    newtonianCapacityOn d (sphere (0 : Euclidean d) R) ≠ 0 := by
  rw [newtonianCapacityOn_sphere d hd hR]
  exact ENNReal.inv_ne_zero.mpr (newtonianSphereLevel_ne_top d hd hR)

theorem canonical_sphere_probability_potential_inside (d : ℕ) (hd : 3 ≤ d)
    {R : ℝ} (hR : 0 < R) (x : Euclidean d) (hx : x ∈ ball (0 : Euclidean d) R) :
    newtonianPotential d
      (canonicalEquilibriumProbability d hd (sphere (0 : Euclidean d) R) (isCompact_sphere _ _)
        (newtonianCapacityOn_sphere_ne_zero d hd hR) : Measure (Euclidean d)) x =
      newtonianSphereLevel d R := by
  rw [canonicalEquilibriumProbability_coe, newtonianPotential_smul,
    canonical_sphere_potential_one_inside d hd hR x hx, mul_one,
    newtonianCapacityOn_sphere d hd hR, inv_inv]

end HarmonicMeasure.Potential

