module

public import BrownianGenerator
public import BrownianPotentialExcessive
public import DirichletCutoff
public import CriticalQuadratic
public import MarkovProcess.Trajectory.ExpectedExitTime

@[expose] public section


/-! Actual Brownian motion exits every bounded ball in finite time almost
surely. A genuine smooth compact quadratic cutoff belongs to the actual
generator domain and has generator at most minus one on the ball. Reuses
Murat Akman's MIT critical quadratic derivative proof and Scott Armstrong's
Apache-2.0 expected-exit-time theorem; both premises are discharged here.
-/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ContDiff Laplacian ZeroAtInfty ENNReal NNReal

namespace HarmonicMeasure.Heat

def ballExitBarrier (d : ℕ) (R : ℝ) (x : Ambient d) : ℝ :=
  dirichletCutoff d R x * BMCompactAnalytic.criticalQuadraticBarrier (0 : Ambient d) 1 0 x

theorem ballExitBarrier_contDiff (d : ℕ) (R : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (ballExitBarrier d R) :=
  (dirichletCutoff_contDiff d R).mul
    (BMCompactAnalytic.contDiff_criticalQuadraticBarrier (0 : Ambient d) 1 0)

theorem ballExitBarrier_hasCompactSupport (d : ℕ) {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (ballExitBarrier d R) := (dirichletCutoff_hasCompactSupport d hR).mul_right

def ballExitBarrierC0 (d : ℕ) (R : ℝ) (hR : 0 < R) : C₀(Ambient d, ℝ) :=
  ⟨⟨ballExitBarrier d R, (ballExitBarrier_contDiff d R).continuous⟩,
    (ballExitBarrier_hasCompactSupport d hR).is_zero_at_infty⟩

theorem laplacian_criticalQuadratic (d : ℕ) (x : Ambient d) :
    Δ (BMCompactAnalytic.criticalQuadraticBarrier (0 : Ambient d) 1 0) x = -2 * (d : ℝ) := by
  let q := BMCompactAnalytic.criticalQuadraticBarrier (0 : Ambient d) 1 0
  have hq : ContDiff ℝ (⊤ : ℕ∞) q := BMCompactAnalytic.contDiff_criticalQuadraticBarrier _ _ _
  have hg : gradient q = (fun y : Ambient d => (-2 : ℝ) • y) := by
    funext y
    simpa only [q, mul_one, sub_zero] using
      BMCompactAnalytic.gradient_criticalQuadraticBarrier (0 : Ambient d) 1 0 y
  rw [←smooth_hessianTrace_eq_laplacian d hq x]
  unfold hessianTrace rawHessian
  rw [hg]
  have hd : HasFDerivAt (fun y : Ambient d => (-2 : ℝ) • y)
      ((-2 : ℝ) • ContinuousLinearMap.id ℝ (Ambient d)) x :=
    (hasFDerivAt_id x).const_smul (-2 : ℝ)
  rw [hd.fderiv]
  change LinearMap.trace ℝ (Ambient d) ((-2 : ℝ) • LinearMap.id) = _
  rw [map_smul, LinearMap.trace_id]
  simp

theorem brownian_ball_exit_ae_finite (d : ℕ) (hd : 1 ≤ d)
    {R : ℝ} (hR : 0 < R) (x : Ambient d) :
    ∀ᵐ omega ∂MarkovProcess.brownianMotionE x,
      MarkovProcess.ContinuousPath.exitTime (ball (0 : Ambient d) R) omega < ⊤ := by
  let f := ballExitBarrierC0 d R hR
  have hf : ContDiff ℝ (⊤ : ℕ∞) (f : Ambient d → ℝ) := ballExitBarrier_contDiff d R
  have hc : HasCompactSupport (f : Ambient d → ℝ) := ballExitBarrier_hasCompactSupport d hR
  let F : (brownianC0Semigroup d).generatorDomain :=
    ⟨f, mem_generatorDomain_brownianC0Semigroup d f hf hc⟩
  have hL (y : Ambient d) (hy : y ∈ ball (0 : Ambient d) R) :
      (brownianC0Semigroup d).generator F y ≤ -1 := by
    have he : (f : Ambient d → ℝ) =ᶠ[𝓝 y]
        BMCompactAnalytic.criticalQuadraticBarrier (0 : Ambient d) 1 0 := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      have hzn : ‖z‖ < R := by simpa only [mem_ball, dist_zero_right] using hz
      change dirichletCutoff d R z * _ = _
      rw [dirichletCutoff_eq_one d hR hzn.le, one_mul]
    rw [brownianC0Semigroup_generator_apply d f hf hc y, (laplacian_congr_nhds he).eq_of_nhds,
      laplacian_criticalQuadratic]
    have hdim : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hm (y : Ambient d) : -‖f‖ ≤ f y := by
    have hb := BoundedContinuousFunction.norm_coe_le_norm f.toBCF y
    rw [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, Real.norm_eq_abs] at hb
    change |f y| ≤ ‖f‖ at hb
    linarith [neg_abs_le (f y)]
  exact (MarkovProcess.isFellerKernelSemigroupE (E := Ambient d)).ae_exitTime_lt_top
    (hP := MarkovProcess.isConservative_heatSemigroupE)
    MarkovProcess.kolmogorovRegular_heatSemigroupE F _ isOpen_ball hL hm x

theorem brownian_ball_exit_mass_one (d : ℕ) (hd : 1 ≤ d)
    {R : ℝ} (hR : 0 < R) (x : Ambient d) :
    brownianExitLaw d (ball (0 : Ambient d) R) isOpen_ball x univ = 1 := by
  rw [brownianExitLaw, MarkovProcess.SubMarkovKernelSemigroup.IsConservative.exitLaw_apply_univ]
  have ha := brownian_ball_exit_ae_finite d hd hR x
  have he : {omega | MarkovProcess.ContinuousPath.exitTime (ball (0 : Ambient d) R) omega < ⊤}
      =ᵐ[MarkovProcess.brownianMotionE x] univ := by
    filter_upwards [ha] with omega homega
    simp only [homega, mem_univ]
  exact (measure_congr he).trans (measure_univ)


end HarmonicMeasure.Heat
