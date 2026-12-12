module

public import HarmonicMeasure.ContactGeometry.TangentGeometry
public import HarmonicMeasure.ContactGeometry.ContactNormal
public import HarmonicMeasure.ContactGeometry.ContactTaylor

@[expose] public section


/-!
Quantitative inward tangent balls for twice continuously differentiable functions. Mathlib's convex-domain mean-value estimates extend the local Taylor argument to a common neighbourhood radius.
-/
noncomputable section
open MeasureTheory Set Filter Metric
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace
namespace HarmonicMeasure.Contact

theorem linearRemainder_hasFDerivAt_of_differentiable (d : ℕ) (v : Ambient d→ℝ)
    (hv : Differentiable ℝ v) (x z : Ambient d) :
    HasFDerivAt (linearRemainder d v x)
      ((InnerProductSpace.toDual ℝ (Ambient d)) (gradient v z-gradient v x)) z := by
  have hL : HasFDerivAt (fun w : Ambient d=>inner ℝ (gradient v x) (w-x))
      (innerSL ℝ (gradient v x)) z := by
    have h0 : HasFDerivAt (innerSL ℝ (gradient v x)) (innerSL ℝ (gradient v x)) (z-x) :=
      (innerSL ℝ (gradient v x)).hasFDerivAt
    have h := h0.comp z ((hasFDerivAt_id z).sub_const x)
    convert! h using 1
  have hb := ((hv z).hasFDerivAt.sub_const (v x)).sub hL
  rw [map_sub,toDual_gradient]
  convert! hb using 1 <;> ext a <;> rfl

theorem quadratic_upper_of_C2_hessian_bound_on_ball (d : ℕ) (v : Ambient d→ℝ)
    (hv : ContDiff ℝ 2 v) (x : Ambient d) (a : ℝ) (ha : 0≤a)
    (M : ℝ) (hM : 0≤M)
    (hH : ∀w∈closedBall x a,‖rawHessian v w‖≤M)
    (z : Ambient d) (hz : ‖z-x‖≤a) :
    v z≤v x+inner ℝ (gradient v x) (z-x)+M*‖z-x‖^2 := by
  have hvD : Differentiable ℝ v := hv.differentiable (by norm_num)
  have hgC : ContDiff ℝ 1 (gradient v) := by
    change ContDiff ℝ 1 (fun y=>(InnerProductSpace.toDual ℝ (Ambient d)).symm (fderiv ℝ v y))
    exact (InnerProductSpace.toDual ℝ (Ambient d)).symm.contDiff.comp
      (hv.fderiv_right (by norm_num))
  have hx : x∈closedBall x a := mem_closedBall_self ha
  have hGrad (w : Ambient d) (hw : w∈closedBall x a) :
      ‖gradient v w-gradient v x‖≤M*‖w-x‖ := by
    exact (convex_closedBall x a).norm_image_sub_le_of_norm_fderiv_le
      (fun y _=>(hgC.differentiable (by norm_num)) y) hH hx hw
  let D := ‖z-x‖
  have hxD : x∈closedBall x D := mem_closedBall_self (norm_nonneg _)
  have hzD : z∈closedBall x D := by simp only [mem_closedBall,dist_eq_norm,D,le_refl]
  have hRD : ∀w∈closedBall x D,‖fderiv ℝ (linearRemainder d v x) w‖≤M*D := by
    intro w hw
    have hwNorm : ‖w-x‖≤D := by simpa only [mem_closedBall,dist_eq_norm] using hw
    have hwA : w∈closedBall x a := by rw [mem_closedBall,dist_eq_norm];exact hwNorm.trans hz
    rw [(linearRemainder_hasFDerivAt_of_differentiable d v hvD x w).fderiv,
      (InnerProductSpace.toDual ℝ (Ambient d)).norm_map]
    exact (hGrad w hwA).trans (mul_le_mul_of_nonneg_left hwNorm hM)
  have hRem := (convex_closedBall x D).norm_image_sub_le_of_norm_fderiv_le
    (fun w _=>(linearRemainder_hasFDerivAt_of_differentiable d v hvD x w).differentiableAt)
    hRD hxD hzD
  have hzero : linearRemainder d v x x=0 := by simp [linearRemainder]
  rw [hzero,sub_zero,Real.norm_eq_abs] at hRem
  have hUpper : linearRemainder d v x z≤M*‖z-x‖^2 := by
    calc
      _ ≤ |linearRemainder d v x z| := le_abs_self _
      _ ≤ (M*D)*‖z-x‖ := hRem
      _ = _ := by dsimp [D];ring
  dsimp [linearRemainder] at hUpper
  linarith

theorem exists_uniform_initial_contact_interval (d : ℕ) (a β M : ℝ)
    (ha : 0<a) (hβ : 0<β) (hM : 0≤M) :
    ∃ κ : ℝ,0<κ ∧ κ≤1 ∧ ∀ (v : Ambient d→ℝ),ContDiff ℝ 2 v →
      ∀x,β≤‖gradient v x‖ → (∀w∈closedBall x a,‖rawHessian v w‖≤M) →
        ∀r : ℝ,0<r → r≤κ → r∈contactRadii d v x := by
  let κ := min 1 (min (a/2) (β/(4*(M+1))))
  have hκ : 0<κ := lt_min zero_lt_one (lt_min (by positivity) (div_pos hβ (by positivity)))
  refine ⟨κ,hκ,min_le_left _ _,?_⟩
  intro v hv x hgrad hH r hr hrκ
  let g := ‖gradient v x‖
  let n := unitGradient (gradient v x)
  change β≤g at hgrad
  have hgp : 0<g := hβ.trans_le hgrad
  have hgn : gradient v x≠0 := norm_pos_iff.mp hgp
  have hn : ‖n‖=1 := unitGradient_norm_eq_one d (gradient v x) hgn
  have hgrad_eq : gradient v x=g•n := by
    dsimp [g,n,unitGradient]
    rw [smul_smul,mul_inv_cancel₀ hgp.ne',one_smul]
  have hra : r≤a/2 := hrκ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrβ : r≤β/(4*(M+1)) := hrκ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hcoeff : M≤g/(2*r) := by
    have h4 := (le_div_iff₀ (by positivity : 0<4*(M+1))).mp hrβ
    apply (le_div_iff₀ (by positivity : 0<2*r)).mpr
    nlinarith [mul_nonneg hr.le hM]
  have hxball := point_in_tangent_ball d x n hn.le r hr.le
  change 0<r ∧ x∈closedBall (x-r•n) r ∧ IsMaxOn v (closedBall (x-r•n) r) x
  refine ⟨hr,hxball,?_⟩
  intro z hz
  have hzc : dist z (x-r•n)≤r := mem_closedBall.mp hz
  have hcx : dist (x-r•n) x≤r := by simpa only [dist_comm] using mem_closedBall.mp hxball
  have hzx : ‖z-x‖≤a := by
    have ht := dist_triangle z (x-r•n) x
    rw [dist_eq_norm z x] at ht
    linarith
  have hTaylor := quadratic_upper_of_C2_hessian_bound_on_ball d v hv x a ha.le M hM hH z hzx
  have hBall := tangent_ball_inner_bound d x n z hn r hr hz
  have hInner : inner ℝ (gradient v x) (z-x)=g*inner ℝ n (z-x) := by
    rw [hgrad_eq,inner_smul_left]
    simp
  rw [hInner] at hTaylor
  have hloss : g*inner ℝ n (z-x)+M*‖z-x‖^2≤0 := by
    have hG := mul_le_mul_of_nonneg_left hBall hgp.le
    calc
      _ ≤ g*(-(‖z-x‖^2)/(2*r))+M*‖z-x‖^2 := by linarith
      _ = ‖z-x‖^2*(M-g/(2*r)) := by field_simp [hr.ne'];ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hcoeff)
  calc
    v z≤v x+g*inner ℝ n (z-x)+M*‖z-x‖^2 := hTaylor
    _ = v x+(g*inner ℝ n (z-x)+M*‖z-x‖^2) := by ring
    _ ≤ v x := by linarith only [hloss]

theorem exists_uniform_normalized_contact_radius (d : ℕ) (a β M V : ℝ)
    (ha : 0<a) (hβ : 0<β) (hM : 0≤M) (hV : 0<V) :
    ∃ κ ε : ℝ,0<κ ∧ κ≤1 ∧ 0<ε ∧ ∀ (v : Ambient d→ℝ),ContDiff ℝ 2 v →
      ∀x,0<v x → v x≤V → β≤‖gradient v x‖ →
        (∀w∈closedBall x a,‖rawHessian v w‖≤M) →
        κ∈contactRadii d v x ∧ ε≤κ*‖gradient v x‖/v x := by
  obtain ⟨κ,hκ,hκ1,hContact⟩ := exists_uniform_initial_contact_interval d a β M ha hβ hM
  refine ⟨κ,κ*β/V,hκ,hκ1,div_pos (mul_pos hκ hβ) hV,?_⟩
  intro v hv x hpos hupper hgrad hH
  refine ⟨hContact v hv x hgrad hH κ hκ le_rfl,?_⟩
  apply (div_le_div_iff₀ hV hpos).mpr
  exact (mul_le_mul_of_nonneg_left hupper (mul_nonneg hκ.le hβ.le)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgrad hκ.le) hV.le)

end HarmonicMeasure.Contact
