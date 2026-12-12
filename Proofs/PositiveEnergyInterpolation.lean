module

public import UniformTangentBall

@[expose] public section


/-! A true local C2 nonnegative-function gradient-energy bound. A single
inward gradient step in the checked quadratic Taylor inequality bounds
|grad v|^2/v without assuming a lower bound for v. -/
noncomputable section
open Filter Set MeasureTheory Metric InnerProductSpace
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace
namespace HarmonicMeasure.Contact
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

theorem energyWeight_le_of_positive_C2_bounds (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ 2 v) (hNonneg : ∀ y,0≤v y) (x : Ambient d) (hx : 0<v x)
    (M H : ℝ) (hM : 0≤M) (hH : 0≤H) (hGrad : ‖gradient v x‖≤M)
    (hHess : ∀ y∈closedBall x 1,‖rawHessian v y‖≤H) :
    energyWeight v x≤4*(M+H+1) := by
  let K : ℝ := M+H+1
  have hK : 0<K := by dsimp only [K];positivity
  have hHK : H≤K := by dsimp only [K];linarith
  let c : ℝ := 1/(2*K)
  have hc : 0<c := by dsimp only [c];positivity
  let g : ℝ := ‖gradient v x‖
  have hg : 0≤g := norm_nonneg _
  have hgM : g≤M := hGrad
  let z : Ambient d := x-c • gradient v x
  have hzVec : z-x= -(c • gradient v x) := by dsimp only [z];abel
  have hzNorm : ‖z-x‖=c*g := by
    rw [hzVec,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos hc]
  have hz1 : ‖z-x‖≤1 := by
    rw [hzNorm]
    have he : c*g=g/(2*K) := by dsimp only [c];ring
    rw [he]
    exact (div_le_iff₀ (by positivity : 0<2*K)).mpr (by dsimp only [K];linarith)
  have hInner : inner ℝ (gradient v x) (z-x)= -c*g^2 := by
    rw [hzVec,inner_neg_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    dsimp only [g]
    ring
  have hTaylor := quadratic_upper_of_C2_hessian_bound_on_ball d v hv x 1 (by norm_num) H hH hHess z hz1
  rw [hInner,hzNorm] at hTaylor
  have hCc : H*c^2≤1/(4*K) := by
    calc
      H*c^2≤K*c^2 := mul_le_mul_of_nonneg_right hHK (sq_nonneg _)
      _=1/(4*K) := by dsimp only [c];field_simp [hK.ne'] <;> ring
  have hcSplit : c=1/(4*K)+1/(4*K) := by
    dsimp only [c]
    field_simp [hK.ne'] <;> ring
  have hCoeff : -c+H*c^2≤ -(1/(4*K)) := by linarith
  have hUpper : v z≤v x-(1/(4*K))*g^2 := by
    have h := mul_le_mul_of_nonneg_right hCoeff (sq_nonneg g)
    nlinarith
  have hProd : (1/(4*K))*g^2≤v x := by linarith [hNonneg z]
  have hDiv : g^2/(4*K)≤v x := by simpa only [div_eq_mul_inv,one_div,mul_comm,one_mul] using hProd
  have hQ : g^2≤v x*(4*K) := (div_le_iff₀ (by positivity : 0<4*K)).mp hDiv
  change g^2/v x≤4*K
  exact (div_le_iff₀ hx).mpr (by nlinarith)

end HarmonicMeasure.Contact
