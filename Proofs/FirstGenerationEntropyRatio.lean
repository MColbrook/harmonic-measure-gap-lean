module

public import FiniteWitnessBudget
public import MeshWitnessConditions
public import MeshEnlargementLyapunov
public import WitnessBudgetLimit

@[expose] public section


/-! Literal first-generation entropy quotient at manuscript lines769--774.
The finite witness conditions derive the lower entropy budget and positive
Lyapunov denominator. All coarse, bandwidth, unmatched-mass and enlargement
errors are retained until their actual limits are used. -/
noncomputable section
open Filter
open scoped BigOperators Topology
namespace HarmonicMeasure.WitnessEntropy
open SelfSimilar
set_option maxHeartbeats 1000000
universe u
variable {I : ℕ → Type u} [∀n,Fintype (I n)]

theorem crossEntropyFinite_self {J : Type*} [Fintype J] (p : J → ℝ) :
    crossEntropyFinite p p=entropyNatural p := by
  unfold crossEntropyFinite entropyNatural
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem first_generation_entropy_mesh_ratio_limit
    (p : ∀n,I n → ℝ) (hp : ∀n i,0 ≤ p n i) (hSum : ∀n,∑i,p n i=1)
    (w mesh scale : ∀n,I n → ℝ) (fine : ∀n,Finset (I n))
    (N coarse L : ℕ → ℝ) (s C C0 η B M0 : ℝ)
    (hs : 0 ≤ s) (hC : 0 < C) (hC0 : 0 ≤ C0) (hη : 0 ≤ η) (hB : 0 ≤ B) (hM0 : 0 < M0)
    (hNlim : Tendsto N atTop atTop)
    (hFin : ∀ᶠ n in atTop,MeshWitnessConditions (p n) (w n) (mesh n) (scale n) (fine n)
      s C (N n) (C0*N n) (coarse n) (η*N n+B))
    (hL : ∀ᶠ n in atTop,1 ≤ L n)
    (hMass : Tendsto (fun n => ∑i,w n i) atTop (𝓝 M0))
    (hBad : Tendsto (fun n => (fine n).sum (fun i => p n i-w n i)) atTop (𝓝 0))
    (hCoarse : Tendsto (fun n => coarse n/N n) atTop (𝓝 0))
    (hEnlargement : Tendsto (fun n => Real.log (L n)/N n) atTop (𝓝 0)) :
    ∀δ : ℝ,0 < δ → ∀ᶠ n in atTop,
      s-(s*η)/(M0/2)-δ ≤ entropyNatural (p n)/(∑i,p n i*(-Real.log (mesh n i/L n))) := by
  let ell : ∀n,I n → ℝ := fun n i => -Real.log (mesh n i)
  let H : ℕ → ℝ := fun n => entropyNatural (p n)
  let Λ : ℕ → ℝ := fun n => ∑i,p n i*(-Real.log (mesh n i/L n))
  let bad : ℕ → ℝ := fun n => (fine n).sum (fun i => p n i-w n i)
  let c : ℝ := M0/2
  let A : ℝ := |Real.log C|+Real.log 2
  have hc : 0 < c := half_pos hM0
  have hN : ∀ᶠ n in atTop,0 < N n := by
    filter_upwards [hNlim.eventually (eventually_ge_atTop 1)] with n hn
    exact zero_lt_one.trans_le hn
  have hMassLow : ∀ᶠ n in atTop,M0/2 ≤ ∑i,w n i :=
    ((tendsto_order.mp hMass).1 (M0/2) (half_lt_self hM0)).mono (fun _ hn => hn.le)
  have hDen : ∀ᶠ n in atTop,c*N n ≤ Λ n := by
    filter_upwards [hFin,hN,hL,hMassLow] with n hf hn hLn hMn
    have hEll (i : I n) : 0 ≤ ell n i :=
      neg_nonneg.mpr (Real.log_nonpos (hf.mesh_positive i).le (hf.mesh_le_one i))
    have hLower := weighted_mesh_lower_of_fine_mass (p n) (w n) (ell n) (fine n) (N n)
      (hp n) hf.nonnegative hf.dominated hEll hn.le hf.fine_log_lower hf.coarse_witness_zero
    have hId : Λ n=(∑i,p n i*ell n i)+Real.log (L n) :=
      finite_mesh_enlargement_identity (p n) (mesh n) (L n) (hSum n) hf.mesh_positive (zero_lt_one.trans_le hLn)
    have hMassW := mul_le_mul_of_nonneg_left hMn hn.le
    have hLog : 0 ≤ Real.log (L n) := Real.log_nonneg hLn
    dsimp only [c]
    nlinarith only [hLower,hId,hMassW,hLog]
  have hBudget : ∀ᶠ n in atTop,s*Λ n-s*coarse n-s*Real.log (L n)-s*C0*1*N n*bad n-
      s*(η*N n+B)-A ≤ H n := by
    filter_upwards [hFin,hN,hL] with n hf hn hLn
    have hUpper : ∀i,p n i ≤ 1*p n i := by intro i;rw [one_mul]
    have hFinite := crossEntropy_fine_witness_budget (p n) (p n) (w n) (ell n) (scale n) (fine n)
      s 1 C (C0*N n) (coarse n) (η*N n+B) (hp n) (hp n) hf.nonnegative hf.dominated
      (hSum n) (hSum n) hUpper hs zero_lt_one hC (mul_nonneg hC0 hn.le) hf.coarse_nonnegative
      (by positivity) hf.fine_log_upper hf.coarse_log_upper hf.fine_scale_positive hf.fine_mass hf.bandwidth_control
    rw [crossEntropyFinite_self] at hFinite
    simp only [one_mul,mul_one] at hFinite
    have hId : Λ n=(∑i,p n i*ell n i)+Real.log (L n) :=
      finite_mesh_enlargement_identity (p n) (mesh n) (L n) (hSum n) hf.mesh_positive (zero_lt_one.trans_le hLn)
    rw [hId]
    dsimp only [H,bad,A] at ⊢
    nlinarith only [hFinite]
  exact eventual_ratio_lower_from_witness_budget atTop H Λ N bad coarse (fun n => Real.log (L n))
    s η c C0 1 B A hs hη hc hN hNlim hDen hBudget hBad hCoarse hEnlargement

end HarmonicMeasure.WitnessEntropy
