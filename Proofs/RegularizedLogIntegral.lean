module

public import HarmonicMeasure.RegularizedLogGradient
public import WeakDivergence
public import EuclideanDivergence

@[expose] public section


/-! Actual compact-test integration of the regularized log-gradient identity.
The integration-by-parts proof is reused from the attributed MIT Akman port,
WeakDivergence.lean, with its coordinate/trace dictionary. No weak PDE or
integrability assertion is postulated here. -/

noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.Reduction
open scoped Topology ContDiff InnerProductSpace

namespace HarmonicMeasure.Contact

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem regularizedLogNorm_contDiff {ε : ℝ} (hε : 0<ε) :
    ContDiff ℝ ∞ (regularizedLogNorm ε : E → ℝ) := by
  have hq : ContDiff ℝ ∞ (fun a : E => ‖a‖^2+ε^2) :=
    (contDiff_id.norm_sq (𝕜 := ℝ)).add contDiff_const
  exact (hq.log (fun a => (regularized_denominator_pos hε a).ne')).const_smul (1/2 : ℝ)

theorem regularizedLogGradient_contDiff (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) {ε : ℝ} (hε : 0<ε) :
    ContDiff ℝ ∞ (regularizedLogGradient v ε) :=
  ((regularizedLogNorm_contDiff hε).comp (smooth_gradient d v hv)).smul
    (smooth_gradient d v hv)

/-- The regularized normal Hessian term equals minus the literal weighted
f log(g_epsilon) and the literal cutoff boundary term. Every integral is
proved integrable for the actual smooth function and compact test. -/
theorem regularizedLogGradient_integral_identity (d : ℕ) (v ψ : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    {ε : ℝ} (hε : 0<ε) :
    Integrable (fun x => ψ x*(regularizedLogNorm ε (gradient v x)*hessianTrace v x)) ∧
      Integrable (fun x => ψ x*regularizedNormalSecond ε (rawHessian v x) (gradient v x)) ∧
      Integrable (fun x => regularizedLogNorm ε (gradient v x)*inner ℝ (gradient v x) (gradient ψ x)) ∧
      (∫ x, ψ x*regularizedNormalSecond ε (rawHessian v x) (gradient v x)) =
        -(∫ x, ψ x*(regularizedLogNorm ε (gradient v x)*hessianTrace v x))-
          ∫ x, regularizedLogNorm ε (gradient v x)*inner ℝ (gradient v x) (gradient ψ x) := by
  let F : Ambient d → Ambient d := regularizedLogGradient v ε
  have hF : ContDiff ℝ ∞ F := regularizedLogGradient_contDiff d v hv hε
  have hg : Continuous (gradient v) := (smooth_gradient d v hv).continuous
  have hH : Continuous (rawHessian v) := smooth_rawHessian_continuous d v hv
  have hlog : Continuous (fun x => regularizedLogNorm ε (gradient v x)) :=
    (regularizedLogNorm_contDiff hε).continuous.comp hg
  let A : Ambient d → ℝ := fun x => ψ x*(regularizedLogNorm ε (gradient v x)*hessianTrace v x)
  let B : Ambient d → ℝ := fun x => ψ x*regularizedNormalSecond ε (rawHessian v x) (gradient v x)
  have hA : Integrable A :=
    (hψ.continuous.mul (hlog.mul (smooth_hessianTrace_continuous d v hv))).integrable_of_hasCompactSupport hcψ.mul_right
  have hreg : Continuous (fun x => regularizedNormalSecond ε (rawHessian v x) (gradient v x)) := by
    unfold regularizedNormalSecond
    exact (hg.inner (𝕜 := ℝ) (hH.clm_apply hg)).div
      (hg.norm.pow 2 |>.add continuous_const) (fun x => (regularized_denominator_pos hε _).ne')
  have hB : Integrable B :=
    (hψ.continuous.mul hreg).integrable_of_hasCompactSupport hcψ.mul_right
  have hweak := BMCompactPDE.integral_inner_gradient_eq_neg_divergence isOpen_univ
    (F := F) (fun i => ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hF).contDiffOn)
    (φ := ψ) ⟨hψ,hcψ,subset_univ _⟩
  simp only [Measure.restrict_univ] at hweak
  have hdiv (x : Ambient d) : BMCompactPDE.coordinateDivergence F x =
      regularizedLogNorm ε (gradient v x)*hessianTrace v x+
        regularizedNormalSecond ε (rawHessian v x) (gradient v x) := by
    change (∑ i : Fin d, gradient (fun y => F y i) x i) = _
    rw [← BMCompactPDE.classicalDivergence_eq_sum_gradient_coordinates
      (hF.differentiable (by simp) x)]
    exact regularizedLogGradient_trace d v hv hε x
  have hboundary (x : Ambient d) : inner ℝ (F x) (gradient ψ x) =
      regularizedLogNorm ε (gradient v x)*inner ℝ (gradient v x) (gradient ψ x) := by
    simp only [F,regularizedLogGradient,real_inner_smul_left]
  have hbInt : Integrable (fun x => regularizedLogNorm ε (gradient v x)*inner ℝ (gradient v x) (gradient ψ x)) :=
    hweak.1.congr (ae_of_all _ hboundary)
  refine ⟨hA,hB,hbInt,?_⟩
  have hEq : (∫ x, regularizedLogNorm ε (gradient v x)*inner ℝ (gradient v x) (gradient ψ x)) =
      -((∫ x, A x)+(∫ x, B x)) := by
    calc
      _ = ∫ x, inner ℝ (F x) (gradient ψ x) := integral_congr_ae (ae_of_all _ (fun x => (hboundary x).symm))
      _ = -(∫ x, BMCompactPDE.coordinateDivergence F x*ψ x) := hweak.2.2
      _ = -((∫ x, A x)+(∫ x, B x)) := by
        rw [← integral_add hA hB]
        congr 1
        apply integral_congr_ae
        filter_upwards [] with x
        rw [hdiv x]
        dsimp [A,B]
        ring
  change (∫ x, B x) = -(∫ x, A x)-_ 
  linarith


end HarmonicMeasure.Contact
