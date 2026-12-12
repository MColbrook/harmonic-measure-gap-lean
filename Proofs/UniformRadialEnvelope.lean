module

public import UniformEnvelopeBounds

@[expose] public section


/-! A common actual lower-increment constant on a whole compact center
region. It is constructed before the center is quantified. -/
noncomputable section
open Set Filter MeasureTheory
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace
namespace HarmonicMeasure.Contact

theorem actual_radialEnvelope_uniform_from_bounds (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (P : ℝ) (hP : 0≤P) (hbound : ∀ z, v z≤P)
    (A B m₀ M H : ℝ) (hA : 0<A) (hAB : A≤B) (hm : 0<m₀) (hM : 0<M) (hH : 0<H)
    {G : ℝ → ℝ} (hG : Relaxation.IsWeight G) {ε : ℝ} (hε : 0<ε) :
    ∃ N : ℝ, 0≤N ∧ ∀ y : Ambient d, m₀≤v y →
      (∀ z∈Metric.closedBall y (B+1), ‖gradient v z‖≤M) →
      (∀ z∈Metric.closedBall y (B+1), ‖rawHessian v z‖≤H) →
      ∀ s∈Icc A B, ∀ t∈Icc A B, s≤t →
        -N*(t-s)≤radialEnvelopeFunctional d v (fullCutoffWeight G ε) t y-
          radialEnvelopeFunctional d v (fullCutoffWeight G ε) s y := by
  let I := Icc A B
  let Γ : ℝ → ℝ := fullCutoffGamma G ε
  let C := 2*H
  have hC : 0<C := by dsimp [C];positivity
  have hB : 0<B := hA.trans_le hAB
  obtain ⟨hΓmono,hΓBound,K,hK,hΓL⟩ := fullCutoffGamma_properties hG hε
  let La := B*(M/m₀^2)+m₀⁻¹*1
  let Lb := P*(A⁻¹*(1/A^2)+A⁻¹*(1/A^2))+(A⁻¹*A⁻¹)*M
  let N := (P*(A⁻¹*A⁻¹))*(K*((B*m₀⁻¹)*C+La*M))+Lb*(2*G 2)
  have hG2 : 0≤G 2 := hG.nonnegative 2 (by norm_num)
  have hLa : 0≤La := by dsimp [La];positivity
  have hLb : 0≤Lb := by dsimp [Lb];positivity
  have hN : 0≤N := by dsimp [N];positivity
  refine ⟨N,hN,?_⟩
  intro y hmin hgrad hHess
  let q : ℝ → ℝ := fun r => ballMaximum d v r y
  let f : ℝ → ℝ := radiusRightDerivative d v y
  let a : ℝ → ℝ := fun r => r*(q r)⁻¹
  let b : ℝ → ℝ := fun r => q r*(r⁻¹*r⁻¹)
  have hr (r : ℝ) (hr : r∈I) : 0<r := hA.trans_le hr.1
  have hy : y∈Metric.closedBall y (0 : ℝ) := Metric.mem_closedBall_self le_rfl
  have hgrad' : ∀ z∈Metric.closedBall y (0+(B+1)), ‖gradient v z‖≤M := by simpa only [zero_add] using hgrad
  have hqLower (r : ℝ) (hrI : r∈I) : m₀≤q r :=
    hmin.trans (le_ballMaximum d v hv.continuous r (hr r hrI).le y y (Metric.mem_closedBall_self (hr r hrI).le))
  have hqBound : ∀ r∈I, 0≤q r ∧ q r≤P := by
    intro r hrI
    obtain ⟨x,hx,heq,hmaxQ⟩ := ballMaximum_attained d v hv.continuous r (hr r hrI).le y
    exact ⟨(hm.trans_le (hqLower r hrI)).le,heq.symm.trans_le (hbound x)⟩
  have hql : ∀ s∈I, ∀ t∈I, |q s-q t|≤M*|s-t| := by
    intro s hs t ht
    have h := ballMaximum_abs_sub_le_of_gradient_bound d v hv y y y 0 (B+1) M s t
      hM.le hgrad' hy hy (hr s hs) (hr t ht) (by linarith [hs.2]) (by linarith [ht.2])
    simpa only [sub_self,norm_zero,zero_add] using h
  have hf : ∀ r∈I, 0≤f r ∧ f r≤M := by
    intro r hrI
    exact ⟨radiusRightDerivative_nonneg d v hv.continuous y r (hr r hrI).le,
      actual_rightDeriv_le_gradient_bound d v hv y y 0 (B+1) M r hM.le hgrad' hy (hr r hrI) (by linarith [hrI.2])⟩
  have hCorr := ballMaximum_convex_quadratic_of_hessian_bound d v hv y H (A/2) (B+1) hH.le (by linarith) hHess
  have hIn (r : ℝ) (hrI : r∈I) : r∈interior (Icc (A/2) (B+1)) := by
    rw [interior_Icc]
    exact ⟨by linarith [hrI.1],by linarith [hrI.2]⟩
  have hfInc : ∀ s∈I, ∀ t∈I, s≤t → -C*(t-s)≤f t-f s := by
    intro s hs t ht hst
    have h := radiusRightDerivative_lower_increment d v y H (A/2) (B+1) hCorr s t (hIn s hs) (hIn t ht) hst
    simpa only [C,f,neg_mul,mul_assoc] using h
  have hId : ∀ r∈I, 0≤r ∧ r≤B := by intro r hrI;exact ⟨(hr r hrI).le,hrI.2⟩
  have hIdL : ∀ s∈I, ∀ t∈I, |s-t|≤(1 : ℝ)*|s-t| := by intros;simp
  obtain ⟨hqInv,hqInvL⟩ := nonnegative_lipschitz_inv I q m₀ M hm hM.le hqLower hql
  obtain ⟨hrInv,hrInvL⟩ := nonnegative_lipschitz_inv I (fun r : ℝ => r) A 1 hA (by norm_num)
    (by intro r hrI;exact hrI.1) hIdL
  obtain ⟨hrSq,hrSqL⟩ := nonnegative_lipschitz_product I (fun r : ℝ => r⁻¹) (fun r : ℝ => r⁻¹)
    A⁻¹ A⁻¹ (1/A^2) (1/A^2) (by positivity) (by positivity) (by positivity) (by positivity)
    hrInv hrInv hrInvL hrInvL
  obtain ⟨ha,haL⟩ := nonnegative_lipschitz_product I (fun r : ℝ => r) (fun r => (q r)⁻¹)
    B m₀⁻¹ 1 (M/m₀^2) hB.le (by positivity) (by norm_num) (by positivity)
    hId hqInv hIdL hqInvL
  obtain ⟨hb,hbL⟩ := nonnegative_lipschitz_product I q (fun r : ℝ => r⁻¹*r⁻¹)
    P (A⁻¹*A⁻¹) M (A⁻¹*(1/A^2)+A⁻¹*(1/A^2)) hP (by positivity) hM.le (by positivity)
    hqBound hrSq hql hrSqL
  have hF (r : ℝ) (hrI : r∈I) : radialEnvelopeFunctional d v (fullCutoffWeight G ε) r y=b r*Γ (a r*f r) := by
    rw [radialEnvelopeFunctional_gamma d v (fullCutoffWeight G ε) r y (hr r hrI).ne'
      (ne_of_gt (hm.trans_le (hqLower r hrI)))]
    have hz : a r*f r=r*f r/q r := by dsimp [a];ring
    have hcoef : b r=q r/r^2 := by dsimp [b];field_simp [(hr r hrI).ne'] <;>ring
    rw [hcoef,hz]
    rfl
  intro s hs t ht hst
  have hδ : 0≤t-s := sub_nonneg.mpr hst
  have hinner := lower_increment_mul (a s) (a t) (f s) (f t) (B*m₀⁻¹) M C La (t-s)
    hδ (by positivity) hM.le hC.le hLa (ha s hs).1 (ha t ht).1 (ha t ht).2
    (hf s hs).1 (hf s hs).2 (hfInc s hs t ht hst)
    (by simpa only [abs_of_nonneg hδ] using haL t ht s hs)
  have hcomp := lower_increment_monotone_lipschitz Γ K ((B*m₀⁻¹)*C+La*M) (t-s) (a s*f s) (a t*f t)
    hK (by positivity) hδ (mul_nonneg (ha s hs).1 (hf s hs).1)
    (mul_nonneg (ha t ht).1 (hf t ht).1) hΓmono
    (hΓL _ (mul_nonneg (ha t ht).1 (hf t ht).1) _ (mul_nonneg (ha s hs).1 (hf s hs).1)) hinner
  rw [hF s hs,hF t ht]
  exact lower_increment_mul (b s) (b t) (Γ (a s*f s)) (Γ (a t*f t)) (P*(A⁻¹*A⁻¹)) (2*G 2)
    (K*((B*m₀⁻¹)*C+La*M)) Lb (t-s) hδ (by positivity) (by positivity) (by positivity) hLb
    (hb s hs).1 (hb t ht).1 (hb t ht).2
    (hΓBound _ (mul_nonneg (ha s hs).1 (hf s hs).1)).1
    (hΓBound _ (mul_nonneg (ha s hs).1 (hf s hs).1)).2 hcomp
    (by simpa only [abs_of_nonneg hδ] using hbL t ht s hs)

/-- The actual smooth positive function supplies all finite bounds, so this
is a genuine compact-center estimate with no envelope regularity premise. -/
theorem exists_actual_uniform_radialEnvelope_lower_increment (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0<v x) (P : ℝ) (hbound : ∀ z, v z≤P)
    (y₀ : Ambient d) (S A B : ℝ) (hS : 0≤S) (hA : 0<A) (hAB : A≤B)
    {G : ℝ → ℝ} (hG : Relaxation.IsWeight G) {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0≤C ∧ ∀ y∈Metric.closedBall y₀ S,
      ∀ s∈Icc A B, ∀ t∈Icc A B, s≤t →
        -C*(t-s)≤radialEnvelopeFunctional d v (fullCutoffWeight G ε) t y-
          radialEnvelopeFunctional d v (fullCutoffWeight G ε) s y := by
  obtain ⟨m,M,H,hm,hM,hH,hbounds⟩ :=
    exists_actual_compact_center_bounds d v hv hpos y₀ S B hS (hA.trans_le hAB).le
  obtain ⟨C,hC,hInc⟩ := actual_radialEnvelope_uniform_from_bounds d v hv P
    (hpos y₀ |>.trans_le (hbound y₀) |>.le) hbound A B m M H hA hAB hm hM hH hG hε
  refine ⟨C,hC,?_⟩
  intro y hy
  exact hInc y (hbounds y hy).1 (fun z hz => ((hbounds y hy).2 z hz).1)
    (fun z hz => ((hbounds y hy).2 z hz).2)

/-- Lower increments imply the actual derivative lower bound. If a
classical derivative fails to exist, Lean's derivative is zero; that case
is handled explicitly. -/
theorem derivative_lower_of_lower_increment (F : ℝ → ℝ) (A B C : ℝ) (hC : 0≤C)
    (hInc : ∀ s∈Icc A B, ∀ t∈Icc A B, s≤t → -C*(t-s)≤F t-F s)
    (r : ℝ) (hr : r∈Ioo A B) : -C≤deriv F r := by
  have hMono : MonotoneOn (fun s => F s+C*s) (Icc A B) := by
    intro s hs t ht hst
    have h := hInc s hs t ht hst
    linarith
  by_cases hDiff : DifferentiableAt ℝ F r
  · have hNonneg := hMono.derivWithin_nonneg (x := r)
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)] at hNonneg
    have hD := (hDiff.hasDerivAt.add ((hasDerivAt_id r).const_mul C)).deriv
    have hEq : deriv (fun s => F s+C*s) r=deriv F r+C := by
      convert! hD using 1 <;> simp only [Pi.add_apply,id_eq,mul_one]
    rw [hEq] at hNonneg
    linarith
  · rw [deriv_zero_of_not_differentiableAt hDiff]
    linarith

end HarmonicMeasure.Contact

