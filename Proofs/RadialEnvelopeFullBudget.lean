module

public import RadialEnvelopeBudget

@[expose] public section


/-! Removal of the zero-radius endpoint for the actual Fε, and its genuine
full radius integral bound. The bound is independent of ε and of all local
semiconvexity, gradient, and positive lower-bound constants. -/
noncomputable section
open Set Filter MeasureTheory
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace
namespace HarmonicMeasure.Contact

theorem actual_ballMaximum_pos_le (d : ℕ) (v : Ambient d → ℝ) (hv : Continuous v)
    (y : Ambient d) (hpos : 0<v y) (P : ℝ) (hbound : ∀ z, v z≤P)
    (r : ℝ) (hr : 0≤r) : 0<ballMaximum d v r y ∧ ballMaximum d v r y≤P := by
  have hlo := le_ballMaximum d v hv r hr y y (Metric.mem_closedBall_self hr)
  obtain ⟨x,hx,heq,hm⟩ := ballMaximum_attained d v hv r hr y
  exact ⟨hpos.trans_le hlo,heq.symm.trans_le (hbound x)⟩

theorem actual_radialEnvelope_nonneg_le (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (y : Ambient d) (hpos : 0<v y)
    (P : ℝ) (hbound : ∀ z, v z≤P) (r : ℝ) (hr : 0<r)
    {G : ℝ → ℝ} (hG : Relaxation.IsWeight G) {ε : ℝ} (hε : 0<ε) :
    0≤radialEnvelopeFunctional d v (fullCutoffWeight G ε) r y ∧
      radialEnvelopeFunctional d v (fullCutoffWeight G ε) r y≤(P/r^2)*(2*G 2) := by
  obtain ⟨hq,hqP⟩ := actual_ballMaximum_pos_le d v hv.continuous y hpos P hbound r hr.le
  have hg := radiusRightDerivative_nonneg d v hv.continuous y r hr.le
  have hz : 0≤r*radiusRightDerivative d v y r/ballMaximum d v r y := by positivity
  have hΓ := (fullCutoffGamma_properties hG hε).2.1 _ hz
  have hG2 : 0≤G 2 := hG.nonnegative 2 (by norm_num)
  rw [radialEnvelopeFunctional_gamma d v (fullCutoffWeight G ε) r y hr.ne' hq.ne']
  change 0≤(ballMaximum d v r y/r^2)*fullCutoffGamma G ε _ ∧
    (ballMaximum d v r y/r^2)*fullCutoffGamma G ε _≤_
  constructor
  · exact mul_nonneg (by positivity) hΓ.1
  · exact mul_le_mul (div_le_div_of_nonneg_right hqP (sq_nonneg r)) hΓ.2 hΓ.1
      (div_nonneg ((hpos.trans_le (hbound y)).le) (sq_nonneg r))

theorem actual_radialEnvelope_eventually_zero (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (y : Ambient d) (hpos : 0<v y)
    (G : ℝ → ℝ) {ε : ℝ} (hε : 0<ε) :
    ∃ a : ℝ, 0<a ∧ a≤1/2 ∧
      ∀ r∈Icc (0 : ℝ) a, radialEnvelopeFunctional d v (fullCutoffWeight G ε) r y=0 := by
  obtain ⟨M,hM,hgrad⟩ := exists_positive_gradient_bound d v hv y 2 (by norm_num)
  let a := min (1/2 : ℝ) (ε*v y/(2*(M+1)))
  have ha : 0<a := by dsimp [a];positivity
  have haHalf : a≤1/2 := min_le_left _ _
  have haRat : a≤ε*v y/(2*(M+1)) := min_le_right _ _
  refine ⟨a,ha,haHalf,?_⟩
  intro r hr
  by_cases hr0 : r=0
  · simp [hr0,radialEnvelopeFunctional]
  have hrp : 0<r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
  have hqLower : v y≤ballMaximum d v r y :=
    le_ballMaximum d v hv.continuous r hr.1 y y (Metric.mem_closedBall_self hr.1)
  have hq : 0<ballMaximum d v r y := hpos.trans_le hqLower
  have hgrad' : ∀ z∈Metric.closedBall y (0+2), ‖gradient v z‖≤M := by simpa only [zero_add] using hgrad
  have hd := actual_rightDeriv_le_gradient_bound d v hv y y 0 2 M r hM.le hgrad'
    (Metric.mem_closedBall_self le_rfl) hrp (by linarith [hr.2])
  have hd0 := radiusRightDerivative_nonneg d v hv.continuous y r hr.1
  have hrRat : r*(2*(M+1))≤ε*v y :=
    (le_div_iff₀ (by positivity : 0<2*(M+1))).mp (hr.2.trans haRat)
  have hz : r*radiusRightDerivative d v y r/ballMaximum d v r y≤ε := by
    calc
      _ ≤ r*radiusRightDerivative d v y r/v y :=
        div_le_div_of_nonneg_left (mul_nonneg hr.1 hd0) hpos hqLower
      _ ≤ r*M/v y := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd hr.1) hpos.le
      _ ≤ ε := (div_le_iff₀ hpos).mpr (by nlinarith)
  simp only [radialEnvelopeFunctional,fullCutoffWeight,Relaxation.cutoff_eq_zero hε hz,mul_zero]

theorem actual_radialEnvelope_full_radius_budget (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (y : Ambient d) (hpos : 0<v y)
    (P : ℝ) (hbound : ∀ z, v z≤P)
    {G : ℝ → ℝ} (hG : Relaxation.IsWeight G) {ε : ℝ} (hε : 0<ε) :
    IntervalIntegrable (deriv (fun r => radialEnvelopeFunctional d v (fullCutoffWeight G ε) r y)) volume 0 1 ∧
      (∫ r in (0 : ℝ)..1, deriv (fun s => radialEnvelopeFunctional d v (fullCutoffWeight G ε) s y) r)≤P*(2*G 2) := by
  let F : ℝ → ℝ := fun r => radialEnvelopeFunctional d v (fullCutoffWeight G ε) r y
  obtain ⟨a,ha,haHalf,hF0⟩ := actual_radialEnvelope_eventually_zero d v hv y hpos G hε
  have ha1 : a≤1 := by linarith
  have hAE : deriv F =ᵐ[volume.restrict (Ioo (0 : ℝ) a)] (fun _ => (0 : ℝ)) := by
    rw [EventuallyEq,ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall (fun r hr => deriv_zero_inside_zero_interval hF0 hr)
  have hI0 : IntervalIntegrable (deriv F) volume 0 a := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le]
    exact (integrable_zero ℝ ℝ (volume.restrict (Ioo (0 : ℝ) a))).congr hAE.symm
  have hInt0 : (∫ r in (0 : ℝ)..a, deriv F r)=0 := by
    rw [intervalIntegral.integral_of_le ha.le,←Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      integral_congr_ae hAE,MeasureTheory.integral_zero]
  obtain ⟨hI1,hbudget⟩ := actual_radialEnvelope_radius_budget d v hv y hpos P hbound a 1 ha ha1 hG hε
  have hFa : F a=0 := hF0 a ⟨ha.le,le_rfl⟩
  have hUpper := (actual_radialEnvelope_nonneg_le d v hv y hpos P hbound 1 (by norm_num) hG hε).2
  refine ⟨hI0.trans hI1,?_⟩
  rw [←intervalIntegral.integral_add_adjacent_intervals hI0 hI1,hInt0,zero_add]
  change (∫ r in a..1,deriv F r)≤_ at hbudget ⊢
  change (∫ r in a..1,deriv F r)≤F 1-F a at hbudget
  rw [hFa,sub_zero] at hbudget
  exact hbudget.trans (by simpa only [one_pow,div_one] using hUpper)

end HarmonicMeasure.Contact
