module

public import RadialEnvelopeDerivative
public import ContinuedCutoffGamma
public import RightDerivativeBounds
public import BoundedLipschitzCalculus
public import LowerIncrementCalculus

@[expose] public section


/-! A genuine radius lower-increment bound for the paper's literal Fε.
Every coefficient estimate below is derived from the actual ball maximum,
its actual right derivative, smooth v, and the actual admissible weight. -/
noncomputable section
open Set Filter MeasureTheory
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace
namespace HarmonicMeasure.Contact

theorem actual_radialEnvelope_lower_increment (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (y : Ambient d) (hpos : 0<v y)
    (P : ℝ) (hbound : ∀ z, v z≤P) (A B : ℝ) (hA : 0<A) (hAB : A≤B)
    {G : ℝ → ℝ} (hG : Relaxation.IsWeight G) {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0≤C ∧ ∀ s ∈ Icc A B, ∀ t ∈ Icc A B, s≤t →
      -C*(t-s) ≤ radialEnvelopeFunctional d v (fullCutoffWeight G ε) t y-
        radialEnvelopeFunctional d v (fullCutoffWeight G ε) s y := by
  let I := Icc A B
  let q : ℝ → ℝ := fun r => ballMaximum d v r y
  let f : ℝ → ℝ := radiusRightDerivative d v y
  let a : ℝ → ℝ := fun r => r*(q r)⁻¹
  let b : ℝ → ℝ := fun r => q r*(r⁻¹*r⁻¹)
  let Γ : ℝ → ℝ := fullCutoffGamma G ε
  have hB : 0<B := hA.trans_le hAB
  have hP : 0≤P := (hpos.trans_le (hbound y)).le
  have hr (r : ℝ) (hr : r∈I) : 0<r := hA.trans_le hr.1
  obtain ⟨M,hM,hgrad⟩ := exists_positive_gradient_bound d v hv y (B+1) (by linarith)
  have hy : y∈Metric.closedBall y (0 : ℝ) := Metric.mem_closedBall_self le_rfl
  have hgrad' : ∀ z∈Metric.closedBall y (0+(B+1)), ‖gradient v z‖≤M := by simpa only [zero_add] using hgrad
  have hqLower (r : ℝ) (hrI : r∈I) : v y≤q r :=
    le_ballMaximum d v hv.continuous r (hr r hrI).le y y (Metric.mem_closedBall_self (hr r hrI).le)
  have hqBound : ∀ r∈I, 0≤q r ∧ q r≤P := by
    intro r hrI
    obtain ⟨x,hx,heq,hm⟩ := ballMaximum_attained d v hv.continuous r (hr r hrI).le y
    exact ⟨(hpos.trans_le (hqLower r hrI)).le,heq.symm.trans_le (hbound x)⟩
  have hql : ∀ s∈I, ∀ t∈I, |q s-q t|≤M*|s-t| := by
    intro s hs t ht
    have h := ballMaximum_abs_sub_le_of_gradient_bound d v hv y y y 0 (B+1) M s t
      hM.le hgrad' hy hy (hr s hs) (hr t ht) (by linarith [hs.2]) (by linarith [ht.2])
    simpa only [sub_self,norm_zero,zero_add] using h
  have hf : ∀ r∈I, 0≤f r ∧ f r≤M := by
    intro r hrI
    exact ⟨radiusRightDerivative_nonneg d v hv.continuous y r (hr r hrI).le,
      actual_rightDeriv_le_gradient_bound d v hv y y 0 (B+1) M r hM.le hgrad' hy (hr r hrI) (by linarith [hrI.2])⟩
  obtain ⟨C,hC,hD,hfInc⟩ := actual_rightDeriv_exists_and_lower_increment d v hv y A B hA hAB
  have hId : ∀ r∈I, 0≤r ∧ r≤B := by intro r hrI;exact ⟨(hr r hrI).le,hrI.2⟩
  have hIdL : ∀ s∈I, ∀ t∈I, |s-t|≤(1 : ℝ)*|s-t| := by intros;simp
  obtain ⟨hqInv,hqInvL⟩ := nonnegative_lipschitz_inv I q (v y) M hpos hM.le hqLower hql
  obtain ⟨hrInv,hrInvL⟩ := nonnegative_lipschitz_inv I (fun r : ℝ => r) A 1 hA (by norm_num)
    (by intro r hrI;exact hrI.1) hIdL
  obtain ⟨hrSq,hrSqL⟩ := nonnegative_lipschitz_product I (fun r : ℝ => r⁻¹) (fun r : ℝ => r⁻¹)
    A⁻¹ A⁻¹ (1/A^2) (1/A^2) (by positivity) (by positivity) (by positivity) (by positivity)
    hrInv hrInv hrInvL hrInvL
  obtain ⟨ha,haL⟩ := nonnegative_lipschitz_product I (fun r : ℝ => r) (fun r => (q r)⁻¹)
    B (v y)⁻¹ 1 (M/(v y)^2) hB.le (by positivity) (by norm_num) (by positivity)
    hId hqInv hIdL hqInvL
  obtain ⟨hb,hbL⟩ := nonnegative_lipschitz_product I q (fun r : ℝ => r⁻¹*r⁻¹)
    P (A⁻¹*A⁻¹) M (A⁻¹*(1/A^2)+A⁻¹*(1/A^2)) hP (by positivity) hM.le (by positivity)
    hqBound hrSq hql hrSqL
  obtain ⟨hΓmono,hΓBound,K,hK,hΓL⟩ := fullCutoffGamma_properties hG hε
  let La := B*(M/(v y)^2)+(v y)⁻¹*1
  let Lb := P*(A⁻¹*(1/A^2)+A⁻¹*(1/A^2))+(A⁻¹*A⁻¹)*M
  let N := (P*(A⁻¹*A⁻¹))*(K*((B*(v y)⁻¹)*C+La*M))+Lb*(2*G 2)
  have hG2 : 0≤G 2 := hG.nonnegative 2 (by norm_num)
  have hLa : 0≤La := by dsimp [La];positivity
  have hLb : 0≤Lb := by dsimp [Lb];positivity
  have hN : 0≤N := by dsimp [N];positivity
  have hF (r : ℝ) (hrI : r∈I) : radialEnvelopeFunctional d v (fullCutoffWeight G ε) r y=b r*Γ (a r*f r) := by
    rw [radialEnvelopeFunctional_gamma d v (fullCutoffWeight G ε) r y (hr r hrI).ne'
      (ne_of_gt (hpos.trans_le (hqLower r hrI)))]
    have hz : a r*f r=r*f r/q r := by dsimp [a];ring
    have hcoef : b r=q r/r^2 := by dsimp [b];field_simp [(hr r hrI).ne'] <;>ring
    rw [hcoef,hz]
    rfl
  refine ⟨N,hN,?_⟩
  intro s hs t ht hst
  have hδ : 0≤t-s := sub_nonneg.mpr hst
  have hinner := lower_increment_mul (a s) (a t) (f s) (f t) (B*(v y)⁻¹) M C La (t-s)
    hδ (by positivity) hM.le hC.le hLa (ha s hs).1 (ha t ht).1 (ha t ht).2
    (hf s hs).1 (hf s hs).2 (hfInc s hs t ht hst)
    (by simpa only [abs_of_nonneg hδ] using haL t ht s hs)
  have hcomp := lower_increment_monotone_lipschitz Γ K ((B*(v y)⁻¹)*C+La*M) (t-s) (a s*f s) (a t*f t)
    hK (by positivity) hδ (mul_nonneg (ha s hs).1 (hf s hs).1)
    (mul_nonneg (ha t ht).1 (hf t ht).1) hΓmono
    (hΓL _ (mul_nonneg (ha t ht).1 (hf t ht).1) _ (mul_nonneg (ha s hs).1 (hf s hs).1)) hinner
  rw [hF s hs,hF t ht]
  exact lower_increment_mul (b s) (b t) (Γ (a s*f s)) (Γ (a t*f t)) (P*(A⁻¹*A⁻¹)) (2*G 2)
    (K*((B*(v y)⁻¹)*C+La*M)) Lb (t-s) hδ (by positivity) (by positivity) (by positivity) hLb
    (hb s hs).1 (hb t ht).1 (hb t ht).2
    (hΓBound _ (mul_nonneg (ha s hs).1 (hf s hs).1)).1
    (hΓBound _ (mul_nonneg (ha s hs).1 (hf s hs).1)).2 hcomp
    (by simpa only [abs_of_nonneg hδ] using hbL t ht s hs)

theorem actual_radialEnvelope_radius_budget (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (y : Ambient d) (hpos : 0<v y)
    (P : ℝ) (hbound : ∀ z, v z≤P) (A B : ℝ) (hA : 0<A) (hAB : A≤B)
    {G : ℝ → ℝ} (hG : Relaxation.IsWeight G) {ε : ℝ} (hε : 0<ε) :
    IntervalIntegrable (deriv (fun r => radialEnvelopeFunctional d v (fullCutoffWeight G ε) r y)) volume A B ∧
      (∫ r in A..B, deriv (fun s => radialEnvelopeFunctional d v (fullCutoffWeight G ε) s y) r)≤
        radialEnvelopeFunctional d v (fullCutoffWeight G ε) B y-
          radialEnvelopeFunctional d v (fullCutoffWeight G ε) A y := by
  obtain ⟨C,hC,hInc⟩ := actual_radialEnvelope_lower_increment d v hv y hpos P hbound A B hA hAB hG hε
  exact radius_budget_of_lower_increment _ A B C hAB hInc

end HarmonicMeasure.Contact
