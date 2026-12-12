module

public import ActualCompanionWitness
public import MeshEnlargementLyapunov
public import MeshWitnessConditions
public import WitnessBudgetLimit

@[expose] public section


/-! Section7's entropy/Lyapunov limit for actual ergodic companions and
actual mesh/L similarities, with varying finite alphabets. The only remaining
witness inputs are the literal mass/scale conditions, positive total witness
mass and vanishing fine unmatched mass; the Brownian source construction is
separate. No entropy estimate, SMB limit or desired dimension bound is input. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped BigOperators ENNReal NNReal Topology
namespace HarmonicMeasure.WitnessEntropy
open SelfSimilar Symbolic FractalGeometry
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096
universe u v
variable {I : ℕ → Type u} [∀n,Fintype (I n)] [∀n,MeasurableSpace (I n)]
  [∀n,MeasurableSingletonClass (I n)]
variable {X : Type v} [MetricSpace X] [Nontrivial X]

theorem actual_companion_witness_ratio_limit
    (S : ∀n,SimilaritySystem (I n) X)
    (ν rho : ∀n,Measure (ℕ→I n)) [∀n,IsProbabilityMeasure (ν n)] [∀n,IsProbabilityMeasure (rho n)]
    (hν : ∀n,Ergodic shiftPlus (ν n)) {a b : ℝ}
    (hTail : ∀n,PrefixTailComparison (ν n) (rho n) a b) (ha : 0 < a) (hb : 0 < b)
    (w mesh scale : ∀n,I n → ℝ) (fine : ∀n,Finset (I n))
    (N coarse L : ℕ → ℝ) (s C C0 η B M0 : ℝ)
    (hs : 0 ≤ s) (hC : 0 < C) (hC0 : 0 ≤ C0) (hη : 0 ≤ η) (hB : 0 ≤ B) (hM0 : 0 < M0)
    (hNlim : Tendsto N atTop atTop)
    (hFin : ∀ᶠ n in atTop,MeshWitnessConditions (digitWeights (rho n)) (w n) (mesh n) (scale n) (fine n)
      s C (N n) (C0*N n) (coarse n) (η*N n+B))
    (hL : ∀ᶠ n in atTop,1 ≤ L n)
    (hRatio : ∀ᶠ n in atTop,∀i,(Dilation.ratio ((S n).maps i) : ℝ)=mesh n i/L n)
    (hMass : Tendsto (fun n => ∑i,w n i) atTop (𝓝 M0))
    (hBad : Tendsto (fun n => (fine n).sum (fun i => digitWeights (rho n) i-w n i)) atTop (𝓝 0))
    (hCoarse : Tendsto (fun n => coarse n/N n) atTop (𝓝 0))
    (hEnlargement : Tendsto (fun n => Real.log (L n)/N n) atTop (𝓝 0)) :
    ∀δ : ℝ,0 < δ → ∀ᶠ n in atTop,
      s-(s*η)/(a*M0/2)-δ ≤ futureEntropy (ν n)/(S n).lyapunov (ν n) := by
  let ell : ∀n,I n → ℝ := fun n i => -Real.log (mesh n i)
  let H : ℕ → ℝ := fun n => futureEntropy (ν n)
  let Λ : ℕ → ℝ := fun n => (S n).lyapunov (ν n)
  let bad : ℕ → ℝ := fun n => (fine n).sum (fun i => digitWeights (rho n) i-w n i)
  let c : ℝ := a*M0/2
  let A : ℝ := |Real.log (b*C)|+Real.log 2+Real.log b
  have hc : 0 < c := by dsimp only [c];positivity
  have hN : ∀ᶠ n in atTop,0 < N n := by
    filter_upwards [hNlim.eventually (eventually_ge_atTop 1)] with n hn
    exact zero_lt_one.trans_le hn
  have hMassLow : ∀ᶠ n in atTop,M0/2 ≤ ∑i,w n i := by
    exact ((tendsto_order.mp hMass).1 (M0/2) (half_lt_self hM0)).mono (fun _ hn => hn.le)
  have hDen : ∀ᶠ n in atTop,c*N n ≤ Λ n := by
    filter_upwards [hFin,hN,hL,hRatio,hMassLow] with n hf hn hLn hRn hMn
    have hEll (i : I n) : 0 ≤ ell n i :=
      neg_nonneg.mpr (Real.log_nonpos (hf.mesh_positive i).le (hf.mesh_le_one i))
    have hLower := actual_companion_witness_mesh_lower (hTail n) ha.le hb.le
      (w n) (ell n) (fine n) (N n) hf.nonnegative hf.dominated hEll hn.le
      hf.fine_log_lower hf.coarse_witness_zero
    have hId : Λ n=(∑i,digitWeights (ν n) i*ell n i)+Real.log (L n) :=
      actual_lyapunov_mesh_enlargement (S n) (ν n) (mesh n) (L n) hf.mesh_positive
        (zero_lt_one.trans_le hLn) hRn
    have hMassW := mul_le_mul_of_nonneg_left hMn (mul_nonneg ha.le hn.le)
    have hLog : 0 ≤ Real.log (L n) := Real.log_nonneg hLn
    dsimp only [c]
    nlinarith only [hLower,hId,hMassW,hLog]
  have hBudget : ∀ᶠ n in atTop,s*Λ n-s*coarse n-s*Real.log (L n)-s*C0*b*N n*bad n-
      s*(η*N n+B)-A ≤ H n := by
    filter_upwards [hFin,hN,hL,hRatio] with n hf hn hLn hRn
    have hRate := actual_companion_witness_entropy_budget (hν n) (hTail n) ha.le hb
      (w n) (ell n) (scale n) (fine n) s C (C0*N n) (coarse n) (η*N n+B)
      hf.nonnegative hf.dominated hs hC (mul_nonneg hC0 hn.le) hf.coarse_nonnegative
      (by positivity) hf.fine_log_upper hf.coarse_log_upper hf.fine_scale_positive hf.fine_mass hf.bandwidth_control
    have hId : Λ n=(∑i,digitWeights (ν n) i*ell n i)+Real.log (L n) :=
      actual_lyapunov_mesh_enlargement (S n) (ν n) (mesh n) (L n) hf.mesh_positive
        (zero_lt_one.trans_le hLn) hRn
    rw [hId]
    dsimp only [H,bad,A] at ⊢
    nlinarith only [hRate]
  exact eventual_ratio_lower_from_witness_budget atTop H Λ N bad coarse (fun n => Real.log (L n))
    s η c C0 b B A hs hη hc hN hNlim hDen hBudget hBad hCoarse hEnlargement

end HarmonicMeasure.WitnessEntropy
