module

public import RegularizedLogIntegral
public import HarmonicMeasure.RegularizedLogLimits
public import HarmonicMeasure.RegularizedLogBoundary
public import HarmonicMeasure.MonotoneIntegralLimit
public import HarmonicMeasure.CriticalSet
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section


/-! The literal compact-test log-gradient identity from Lemma3.1.
The weighted logarithm's integrability is a conclusion, obtained from actual
monotone regularizations and their finite integral limits. -/
noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.Reduction
open scoped Topology ContDiff InnerProductSpace
namespace HarmonicMeasure.Contact

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def regularizationScale (n : ℕ) : ℝ := 1/((n : ℝ)+1)

theorem regularizationScale_pos (n : ℕ) : 0<regularizationScale n := by
  unfold regularizationScale
  positivity

theorem regularizationScale_antitone : Antitone regularizationScale := by
  intro n m hnm
  apply one_div_le_one_div_of_le (by positivity : 0<(n : ℝ)+1)
  exact_mod_cast Nat.add_le_add_right hnm 1

theorem regularizationScale_le_one (n : ℕ) : regularizationScale n≤1 := by
  simpa [regularizationScale] using regularizationScale_antitone (Nat.zero_le n)

theorem regularizationScale_tendsto : Tendsto regularizationScale atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Filter.Eventually.of_forall regularizationScale_pos⟩

theorem regularizedLogNorm_mono {ε η : ℝ} (hε : 0<ε) (hεη : ε≤η) (a : E) :
    regularizedLogNorm ε a≤regularizedLogNorm η a := by
  unfold regularizedLogNorm
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ)≤1/2)
  apply Real.log_le_log (regularized_denominator_pos hε a)
  have hs := mul_self_le_mul_self hε.le hεη
  nlinarith

theorem regularizedLogNorm_tendsto_of_ne_zero (a : E) (ha : a≠0) :
    Tendsto (fun ε : ℝ => regularizedLogNorm ε a) (𝓝 0) (𝓝 (Real.log ‖a‖)) := by
  have hn : ‖a‖^2≠0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  have hc : ContinuousAt (fun ε : ℝ => (1/2 : ℝ)*Real.log (‖a‖^2+ε^2)) 0 :=
    continuousAt_const.mul ((continuousAt_const.add (continuousAt_id.pow 2)).log (by simpa using hn))
  have heq : (1/2 : ℝ)*Real.log (‖a‖^2+(0 : ℝ)^2)=Real.log ‖a‖ := by
    rw [zero_pow (by norm_num : (2 : ℕ)≠0),add_zero,Real.log_pow]
    ring
  simpa only [regularizedLogNorm,heq] using hc.tendsto

/-- The actual weighted logarithm is integrable and satisfies the paper's
identity. Strict positive actual Laplacian supplies the proved null critical
set; neither this integrability nor the desired integral identity is assumed. -/
theorem weighted_log_gradient_identity (d : ℕ) (v ψ : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (htrace : ∀ x,0<hessianTrace v x)
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) (hψ0 : ∀ x,0≤ψ x) :
    Integrable (fun x => ψ x*(Real.log ‖gradient v x‖*hessianTrace v x)) ∧
      (∫ x,ψ x*normalSecond (rawHessian v x) (gradient v x))=
        -(∫ x,ψ x*(Real.log ‖gradient v x‖*hessianTrace v x))-
          ∫ x,Real.log ‖gradient v x‖*inner ℝ (gradient v x) (gradient ψ x) := by
  let R : ℝ → Ambient d → ℝ := fun ε x => ψ x*(regularizedLogNorm ε (gradient v x)*hessianTrace v x)
  let A : Ambient d → ℝ := R 1
  let R0 : Ambient d → ℝ := fun x => ψ x*(Real.log ‖gradient v x‖*hessianTrace v x)
  let fn : ℕ → Ambient d → ℝ := fun n x => A x-R (regularizationScale n) x
  let F : Ambient d → ℝ := fun x => A x-R0 x
  have hReg (ε : ℝ) (hε : 0<ε) := regularizedLogGradient_integral_identity d v ψ hv hψ hcψ hε
  have hA : Integrable A := (hReg 1 (by norm_num)).1
  have hR (n : ℕ) : Integrable (R (regularizationScale n)) := (hReg _ (regularizationScale_pos n)).1
  have hfn (n : ℕ) : Integrable (fn n) := hA.sub (hR n)
  have hfn0 (n : ℕ) : 0≤ᵐ[volume] fn n := ae_of_all _ fun x => by
    have hl := regularizedLogNorm_mono (regularizationScale_pos n) (regularizationScale_le_one n) (gradient v x)
    have hp : 0≤ψ x*hessianTrace v x := mul_nonneg (hψ0 x) (htrace x).le
    change 0≤ψ x*(regularizedLogNorm 1 (gradient v x)*hessianTrace v x)-
      ψ x*(regularizedLogNorm (regularizationScale n) (gradient v x)*hessianTrace v x)
    nlinarith [mul_nonneg hp (sub_nonneg.mpr hl)]
  have hmono : ∀ᵐ x : Ambient d ∂volume,Monotone (fun n => fn n x) := ae_of_all _ fun x n m hnm => by
    apply sub_le_sub_left
    change ψ x*(regularizedLogNorm (regularizationScale m) (gradient v x)*hessianTrace v x)≤
      ψ x*(regularizedLogNorm (regularizationScale n) (gradient v x)*hessianTrace v x)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (regularizedLogNorm_mono (regularizationScale_pos m) (regularizationScale_antitone hnm) (gradient v x))
      (htrace x).le) (hψ0 x)
  have hpoint : ∀ᵐ x : Ambient d ∂volume,Tendsto (fun n => fn n x) atTop (𝓝 (F x)) := by
    filter_upwards [gradient_ne_zero_ae_of_positive_trace d v hv htrace] with x hx
    have hl := (regularizedLogNorm_tendsto_of_ne_zero (gradient v x) hx).comp
      (regularizationScale_tendsto.mono_right nhdsWithin_le_nhds)
    exact tendsto_const_nhds.sub ((hl.mul_const (hessianTrace v x)).const_mul (ψ x))
  have hg : Continuous (gradient v) := (smooth_gradient d v hv).continuous
  have hR0meas : AEStronglyMeasurable R0 :=
    (hψ.continuous.measurable.mul ((Real.measurable_log.comp hg.norm.measurable).mul
      (smooth_hessianTrace_continuous d v hv).measurable)).aestronglyMeasurable
  have hFmeas : AEStronglyMeasurable F := hA.aestronglyMeasurable.sub hR0meas
  have hH := integral_regularizedNormalSecond_tendsto d v ψ hv hψ.continuous hcψ
  have hB := integral_regularized_log_boundary_tendsto d v ψ hv hψ hcψ
  let H : ℝ := ∫ x,ψ x*normalSecond (rawHessian v x) (gradient v x)
  let B : ℝ := ∫ x,Real.log ‖gradient v x‖*inner ℝ (gradient v x) (gradient ψ x)
  have heqFn (n : ℕ) : (∫ x,fn n x)=(∫ x,A x)+
      (∫ x,ψ x*regularizedNormalSecond (regularizationScale n) (rawHessian v x) (gradient v x))+
      ∫ x,regularizedLogNorm (regularizationScale n) (gradient v x)*inner ℝ (gradient v x) (gradient ψ x) := by
    rw [show (fun x => fn n x)=(fun x => A x-R (regularizationScale n) x) from rfl,integral_sub hA (hR n)]
    have hid := (hReg _ (regularizationScale_pos n)).2.2.2
    change _ = -(∫ x,R (regularizationScale n) x)-_ at hid
    linarith
  have hint : Tendsto (fun n => ∫ x,fn n x) atTop (𝓝 ((∫ x,A x)+H+B)) := by
    simp_rw [heqFn]
    exact (tendsto_const_nhds.add (hH.2.comp regularizationScale_tendsto)).add
      (hB.2.comp regularizationScale_tendsto)
  obtain ⟨hFi,hFeq⟩ := HarmonicMeasure.integrable_limit_of_monotone_integral_limit
    volume fn F ((∫ x,A x)+H+B) hfn hfn0 hmono hpoint hFmeas hint
  have hR0 : Integrable R0 := (hA.sub hFi).congr (ae_of_all _ fun x => by dsimp [F];ring)
  refine ⟨hR0,?_⟩
  have hFint : (∫ x,F x)=(∫ x,A x)-∫ x,R0 x := integral_sub hA hR0
  change H=-(∫ x,R0 x)-B
  linarith

end HarmonicMeasure.Contact
