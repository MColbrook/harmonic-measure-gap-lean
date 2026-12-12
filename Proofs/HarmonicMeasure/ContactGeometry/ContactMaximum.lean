module

public import HarmonicMeasure.Reduction.CurvatureRegularity
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section


/-!
Actual Euclidean closed-ball maxima and the elementary maximum principle.
No maximum principle or contact property is postulated as a record field.
Reuses Mathlib's second derivative test, Riesz gradient, chain rule and
compact extrema. The later Hopf argument uses this proved maximum principle.
-/
noncomputable section
open MeasureTheory Set Filter
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace

namespace HarmonicMeasure.Contact

theorem second_deriv_nonpos_of_localMax {f : ℝ → ℝ} {x : ℝ}
    (hmax : IsLocalMax f x) (hc : ContinuousAt f x) :
    deriv (deriv f) x ≤ 0 := by
  by_contra hn
  have hp : 0 < deriv (deriv f) x := lt_of_not_ge hn
  have hmin := isLocalMin_of_deriv_deriv_pos hp hmax.deriv_eq_zero hc
  have heq : f =ᶠ[𝓝 x] (fun _ => f x) := by
    filter_upwards [hmax, hmin] with y hle hge
    exact le_antisymm hle hge
  have hz := Filter.EventuallyEq.iteratedDeriv_eq 2 heq
  have hzero : deriv (deriv f) x = 0 := by
    simpa [iteratedDeriv_succ, iteratedDeriv_zero] using hz
  linarith

theorem line_derivative (d : ℕ) (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v)
    (x a : Ambient d) (s : ℝ) :
    deriv (fun t : ℝ => v (x + t • a)) s =
      inner ℝ (gradient v (x + s • a)) a := by
  have hline : HasDerivAt (fun t : ℝ => x + t • a) a s := by
    convert (hasDerivAt_const s x).add ((hasDerivAt_id s).smul_const a) using 1 <;> simp
    funext t
    rfl
  have hvd := (hv.differentiable (by simp) (x + s • a)).hasFDerivAt
  have hcomp := hvd.comp_hasDerivAt s hline
  have hd : deriv (fun t : ℝ => v (x + t • a)) s = (fderiv ℝ v (x + s • a)) a := by
    simpa only [Function.comp_def] using hcomp.deriv
  exact hd.trans inner_gradient_left.symm

theorem line_gradient_hasDerivAt (d : ℕ) (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v)
    (x a : Ambient d) (s : ℝ) :
    HasDerivAt (fun t : ℝ => gradient v (x + t • a))
      ((rawHessian v (x + s • a)) a) s := by
  have hline : HasDerivAt (fun t : ℝ => x + t • a) a s := by
    convert (hasDerivAt_const s x).add ((hasDerivAt_id s).smul_const a) using 1 <;> simp
    funext t
    rfl
  exact ((smooth_gradient d v hv).differentiable (by simp) (x + s • a)).hasFDerivAt.comp_hasDerivAt s hline

theorem line_second_derivative (d : ℕ) (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v)
    (x a : Ambient d) :
    deriv (deriv (fun t : ℝ => v (x + t • a))) 0 =
      inner ℝ a ((rawHessian v x) a) := by
  have heq : deriv (fun t : ℝ => v (x + t • a)) =
      (fun t => inner ℝ (gradient v (x + t • a)) a) := by
    funext s
    exact line_derivative d v hv x a s
  rw [heq]
  have hi := HasDerivAt.inner ℝ (line_gradient_hasDerivAt d v hv x a 0) (hasDerivAt_const 0 a)
  have hd : HasDerivAt (fun t : ℝ => inner ℝ (gradient v (x + t • a)) a)
      (inner ℝ a ((rawHessian v x) a)) 0 := by
    convert hi using 1 <;> simp [real_inner_comm]
  exact hd.deriv

theorem localMax_hessian_quadratic_nonpos (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (x : Ambient d) (hmax : IsLocalMax v x) (a : Ambient d) :
    inner ℝ a ((rawHessian v x) a) ≤ 0 := by
  have hlineC : Continuous (fun t : ℝ => x + t • a) := by fun_prop
  have hlineAt : Tendsto (fun t : ℝ => x + t • a) (𝓝 0) (𝓝 x) := by
    simpa only [ContinuousAt, zero_smul, add_zero] using hlineC.continuousAt (x := 0)
  have hm : IsLocalMax (fun t : ℝ => v (x + t • a)) 0 := by
    change ∀ᶠ t : ℝ in 𝓝 0, v (x + t • a) ≤ v (x + (0 : ℝ) • a)
    simpa only [zero_smul, add_zero] using hlineAt.eventually hmax
  have h := second_deriv_nonpos_of_localMax hm (hv.continuous.comp hlineC).continuousAt
  rwa [line_second_derivative d v hv x a] at h

theorem localMax_trace_nonpos (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (x : Ambient d) (hmax : IsLocalMax v x) :
    hessianTrace v x ≤ 0 := by
  rw [hessianTrace, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin d) ℝ)]
  change (∑ i : Fin d, inner ℝ ((EuclideanSpace.basisFun (Fin d) ℝ) i)
    ((rawHessian v x) ((EuclideanSpace.basisFun (Fin d) ℝ) i))) ≤ 0
  exact Finset.sum_nonpos (fun i _ => localMax_hessian_quadratic_nonpos d v hv x hmax _)

def ballMaximum (d : ℕ) (v : Ambient d → ℝ) (r : ℝ) (y : Ambient d) : ℝ :=
  sSup (v '' Metric.closedBall y r)

theorem ballMaximum_eq_of_isMaxOn (d : ℕ) (v : Ambient d → ℝ)
    (r : ℝ) (y x : Ambient d) (hx : x ∈ Metric.closedBall y r)
    (hmax : IsMaxOn v (Metric.closedBall y r) x) : ballMaximum d v r y = v x := by
  have hg : IsGreatest (v '' Metric.closedBall y r) (v x) := by
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro z ⟨a, ha, rfl⟩
    exact hmax ha
  exact hg.csSup_eq

theorem ballMaximum_attained (d : ℕ) (v : Ambient d → ℝ) (hv : Continuous v)
    (r : ℝ) (hr : 0 ≤ r) (y : Ambient d) :
    ∃ x ∈ Metric.closedBall y r, v x = ballMaximum d v r y ∧
      IsMaxOn v (Metric.closedBall y r) x := by
  have hne : (Metric.closedBall y r).Nonempty := ⟨y, Metric.mem_closedBall_self hr⟩
  obtain ⟨x, hx, hm⟩ := (isCompact_closedBall y r).exists_isMaxOn hne hv.continuousOn
  exact ⟨x, hx, (ballMaximum_eq_of_isMaxOn d v r y x hx hm).symm, hm⟩

theorem maximizer_on_sphere_of_positive_trace (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (r : ℝ) (y x : Ambient d)
    (hx : x ∈ Metric.closedBall y r) (hmax : IsMaxOn v (Metric.closedBall y r) x)
    (htrace : ∀ z ∈ Metric.ball y r, 0 < hessianTrace v z) :
    x ∈ Metric.sphere y r := by
  apply Metric.mem_sphere.mpr
  apply le_antisymm (Metric.mem_closedBall.mp hx)
  apply le_of_not_gt
  intro hdist
  have hxb : x ∈ Metric.ball y r := Metric.mem_ball.mpr hdist
  have hnb : Metric.closedBall y r ∈ 𝓝 x :=
    mem_of_superset (Metric.isOpen_ball.mem_nhds hxb) Metric.ball_subset_closedBall
  have hloc : IsLocalMax v x := by
    filter_upwards [hnb] with z hz
    exact hmax hz
  have hn := localMax_trace_nonpos d v hv x hloc
  linarith [htrace x hxb]

theorem ballMaximum_boundary_attained (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (r : ℝ) (hr : 0 < r) (y : Ambient d)
    (htrace : ∀ z ∈ Metric.ball y r, 0 < hessianTrace v z) :
    ∃ x ∈ Metric.sphere y r, v x = ballMaximum d v r y ∧
      IsMaxOn v (Metric.closedBall y r) x := by
  obtain ⟨x, hx, heq, hm⟩ := ballMaximum_attained d v hv.continuous r hr.le y
  exact ⟨x, maximizer_on_sphere_of_positive_trace d v hv r y x hx hm htrace, heq, hm⟩

end HarmonicMeasure.Contact

