module

public import UniformRadialEnvelope
public import JointEnvelopeDifferentiability

@[expose] public section


/-! A common zero-radius interval and a common derivative lower bound on
compact center regions for the literal actual Fε. -/
noncomputable section
open Set Filter MeasureTheory
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace
namespace HarmonicMeasure.Contact

theorem exists_actual_uniform_radialEnvelope_zero (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0<v x) (y₀ : Ambient d) (S : ℝ) (hS : 0≤S)
    (G : ℝ → ℝ) {ε : ℝ} (hε : 0<ε) :
    ∃ a : ℝ, 0<a ∧ a≤1/2 ∧ ∀ y∈Metric.closedBall y₀ S,
      ∀ r∈Icc (0 : ℝ) a, radialEnvelopeFunctional d v (fullCutoffWeight G ε) r y=0 := by
  obtain ⟨m,M,H,hm,hM,hH,hbounds⟩ :=
    exists_actual_compact_center_bounds d v hv hpos y₀ S 1 hS (by norm_num)
  let a := min (1/2 : ℝ) (ε*m/(2*(M+1)))
  have ha : 0<a := by dsimp [a];positivity
  have haHalf : a≤1/2 := min_le_left _ _
  have haRat : a≤ε*m/(2*(M+1)) := min_le_right _ _
  refine ⟨a,ha,haHalf,?_⟩
  intro y hy r hr
  by_cases hr0 : r=0
  · simp [hr0,radialEnvelopeFunctional]
  have hrp : 0<r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
  have hqLower : m≤ballMaximum d v r y := (hbounds y hy).1.trans
    (le_ballMaximum d v hv.continuous r hr.1 y y (Metric.mem_closedBall_self hr.1))
  have hgrad : ∀ z∈Metric.closedBall y (0+2), ‖gradient v z‖≤M := by
    intro z hz
    exact ((hbounds y hy).2 z (by convert! hz using 1 <;>norm_num)).1
  have hd := actual_rightDeriv_le_gradient_bound d v hv y y 0 2 M r hM.le hgrad
    (Metric.mem_closedBall_self le_rfl) hrp (by linarith [hr.2])
  have hd0 := radiusRightDerivative_nonneg d v hv.continuous y r hr.1
  have hrRat : r*(2*(M+1))≤ε*m :=
    (le_div_iff₀ (by positivity : 0<2*(M+1))).mp (hr.2.trans haRat)
  have hz : r*radiusRightDerivative d v y r/ballMaximum d v r y≤ε := by
    calc
      _ ≤ r*radiusRightDerivative d v y r/m :=
        div_le_div_of_nonneg_left (mul_nonneg hr.1 hd0) hm hqLower
      _ ≤ r*M/m := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd hr.1) hm.le
      _ ≤ ε := (div_le_iff₀ hm).mpr (by nlinarith)
  simp only [radialEnvelopeFunctional,fullCutoffWeight,Relaxation.cutoff_eq_zero hε hz,mul_zero]

theorem exists_actual_compact_radialDerivative_lower_bound (m : ℕ) (v : Ambient (m+1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0<v x) (P : ℝ) (hbound : ∀ z, v z≤P)
    (y₀ : Ambient (m+1)) (S : ℝ) (hS : 0≤S)
    {G : ℝ → ℝ} (hG : Relaxation.IsWeight G) {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0≤C ∧ ∀ y∈Metric.closedBall y₀ S, ∀ r∈Ioo (0 : ℝ) 1,
      -C≤jointRadialDerivative (m+1) v (fullCutoffWeight G ε) (r,y) := by
  obtain ⟨a,ha,haHalf,hzero⟩ := exists_actual_uniform_radialEnvelope_zero (m+1) v hv hpos y₀ S hS G hε
  obtain ⟨C,hC,hInc⟩ := exists_actual_uniform_radialEnvelope_lower_increment (m+1) v hv hpos P hbound
    y₀ S a 1 hS ha (by linarith) hG hε
  refine ⟨C,hC,?_⟩
  intro y hy r hr
  let F : ℝ → ℝ := fun s => radialEnvelopeFunctional (m+1) v (fullCutoffWeight G ε) s y
  change -C≤deriv F r
  rcases lt_trichotomy r a with hlt | heq | hgt
  · rw [deriv_zero_inside_zero_interval (hzero y hy) ⟨hr.1,hlt⟩]
    linarith
  · subst r
    have hFa : F a=0 := hzero y hy a ⟨ha.le,le_rfl⟩
    have hMin : IsLocalMin F a := by
      change ∀ᶠ s in 𝓝 a, F a≤F s
      filter_upwards [Ioi_mem_nhds ha] with s hs
      rw [hFa]
      exact (actual_radialEnvelope_nonneg_le (m+1) v hv y (hpos y) P hbound s hs hG hε).1
    have hDzero : deriv F a=0 := by
      by_cases hDiff : DifferentiableAt ℝ F a
      · exact hMin.hasDerivAt_eq_zero hDiff.hasDerivAt
      · exact deriv_zero_of_not_differentiableAt hDiff
    rw [hDzero]
    linarith
  · exact derivative_lower_of_lower_increment F a 1 C hC (hInc y hy) r ⟨hgt,hr.2⟩

end HarmonicMeasure.Contact
