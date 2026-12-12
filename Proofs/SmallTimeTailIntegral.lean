module

public import SmallTimeTailLimit
public import PolynomialHeatSmooth

@[expose] public section


/-! Actual heat derivatives of a polynomially bounded remainder which
vanishes near the evaluation point tend to zero uniformly. All derivative
integrals are genuinely integrable and the uniform scalar bound is explicit. -/
noncomputable section
open Filter MeasureTheory Metric Set
open HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology ContDiff
namespace HarmonicMeasure.Annular
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

def gaussianPolynomialTailMoment (d P : ℕ) : ℝ :=
  ∫ z : Ambient d,(1+‖z‖)^(P+3)*Real.exp (-(1/8 : ℝ)*‖z‖^2)

theorem polynomial_heat_vanishing_tail_bound (d : ℕ) [NeZero d]
    (P : ℕ) (C R r : ℝ) (hC : 0≤C) (hR : 0≤R) (hr : 0≤r)
    (f : Ambient d → ℝ) (hf : Measurable f) (hbound : ∀ y,‖f y‖≤C*(1+‖y‖)^P)
    (t : ℝ) (ht : 0<t) (ht1 : t≤1) (x : Ambient d) (hx : ‖x‖≤R)
    (hzero : ∀ y,‖x-y‖<r → f y=0) (n : ℕ) (hn : n≤3) :
    ‖iteratedFDeriv ℝ n (heatConvolution d f t) x‖≤
      (C*(1+R)^P)*smallTimeTailCoefficient d r t*gaussianPolynomialTailMoment d P := by
  let J : Ambient d → ℝ := fun z => (1+‖z‖)^(P+3)*Real.exp (-(1/8 : ℝ)*‖z‖^2)
  let D : ℝ := (C*(1+R)^P)*smallTimeTailCoefficient d r t
  have hD : 0≤D := by dsimp only [D,smallTimeTailCoefficient];positivity
  have hJ : Integrable J := integrable_polynomial_mul_gaussian (P+3) (1/8) (by norm_num)
  have hDom : Integrable (fun y => D*J (x-y)) := (hJ.comp_sub_left x).const_mul D
  have hb (y : Ambient d) : ‖f y • iteratedFDeriv ℝ n (Heat.kernel d t) (x-y)‖≤D*J (x-y) := by
    by_cases hz : ‖x-y‖<r
    · rw [hzero y hz,zero_smul,norm_zero]
      dsimp only [J]
      positivity
    have hK := heat_kernel_off_diagonal_derivative_le d n hn r t hr ht ht1 (x-y) (le_of_not_gt hz)
    have hy : 1+‖y‖≤(1+R)*(1+‖x-y‖) := by
      have h := one_add_norm_sub_le x (x-y)
      have he : x-(x-y)=y := by abel
      rw [he] at h
      exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have hF : ‖f y‖≤(C*(1+R)^P)*(1+‖x-y‖)^P := by
      calc
        ‖f y‖≤C*(1+‖y‖)^P := hbound y
        _≤C*((1+R)*(1+‖x-y‖))^P := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hy P) hC
        _=(C*(1+R)^P)*(1+‖x-y‖)^P := by rw [mul_pow];ring
    rw [norm_smul]
    calc
      ‖f y‖*‖iteratedFDeriv ℝ n (Heat.kernel d t) (x-y)‖≤
          ((C*(1+R)^P)*(1+‖x-y‖)^P)*(smallTimeTailCoefficient d r t*
            ((1+‖x-y‖)^3*Real.exp (-(1/8 : ℝ)*‖x-y‖^2))) :=
        mul_le_mul hF hK (norm_nonneg _) (by positivity)
      _=D*J (x-y) := by dsimp only [D,J];rw [pow_add];ring
  have hDn : Continuous (iteratedFDeriv ℝ n (Heat.kernel d t)) :=
    ((Heat.kernel_contDiff d t).iteratedFDeriv_right (m := ∞) (by simp)).continuous
  have hi := hDom.mono' (hf.aestronglyMeasurable.smul
    (hDn.comp (continuous_const.sub continuous_id)).aestronglyMeasurable) (ae_of_all _ hb)
  rw [polynomial_heat_iteratedFDeriv_eq d f hf P C hC hbound t ht n hn]
  change ‖∫ y,f y • iteratedFDeriv ℝ n (Heat.kernel d t) (x-y)‖≤_
  calc
    ‖∫ y,f y • iteratedFDeriv ℝ n (Heat.kernel d t) (x-y)‖≤
        ∫ y,‖f y • iteratedFDeriv ℝ n (Heat.kernel d t) (x-y)‖ := norm_integral_le_integral_norm _
    _≤∫ y,D*J (x-y) := integral_mono_ae hi.norm hDom (ae_of_all _ hb)
    _=D*gaussianPolynomialTailMoment d P := by
      rw [integral_const_mul,integral_sub_left_eq_self J volume x]
      rfl
    _=_ := rfl

theorem polynomial_heat_vanishing_tail_uniform (d : ℕ) [NeZero d]
    (P : ℕ) (C R r : ℝ) (hC : 0≤C) (hR : 0≤R) (hr : 0<r) :
    ∀ ε : ℝ,0<ε → ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∀ (f : Ambient d → ℝ),Measurable f → (∀ y,‖f y‖≤C*(1+‖y‖)^P) →
        ∀ x : Ambient d,‖x‖≤R → (∀ y,‖x-y‖<r → f y=0) →
          ∀ n : ℕ,n≤3 → ‖iteratedFDeriv ℝ n (heatConvolution d f t) x‖≤ε := by
  intro ε hε
  let M : ℝ := (C*(1+R)^P)*gaussianPolynomialTailMoment d P
  have hLim : Tendsto (fun t => M*smallTimeTailCoefficient d r t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using (smallTimeTailCoefficient_tendsto_zero d r hr).const_mul M
  have hεt := (tendsto_order.mp hLim).2 ε hε
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),t<1 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ)<1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hεt,self_mem_nhdsWithin,h1] with t htε ht0 ht1
  intro f hf hbound x hx hzero n hn
  have h := polynomial_heat_vanishing_tail_bound d P C R r hC hR hr.le f hf hbound
    t ht0 ht1.le x hx hzero n hn
  have he : (C*(1+R)^P)*smallTimeTailCoefficient d r t*gaussianPolynomialTailMoment d P=
      M*smallTimeTailCoefficient d r t := by dsimp only [M];ring
  rw [he] at h
  exact h.trans htε.le

end HarmonicMeasure.Annular
