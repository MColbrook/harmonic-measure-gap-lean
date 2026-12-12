module

public import HarmonicMeasure.BrownianAnnularExponential

@[expose] public section


/-! Finite-range annular iteration. No artificial infinite extension of the
selected dyadic radii is required: geometric assumptions hold only through
the actual final radius. The probability loss comes from the proved actual
stopped-event survival estimate. -/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Approximation
open scoped ENNReal NNReal Topology BigOperators
namespace HarmonicMeasure.Approximation

theorem finite_survival_le_exponential (a p : ℕ → ℝ) (N : ℕ)
    (ha : ∀ n,0 ≤ a n) (h0 : a 0 ≤ 1)
    (hStep : ∀ n,n < N → a (n+1)+p n*a n ≤ a n) :
    a N ≤ Real.exp (-(∑ j∈Finset.range N,p j)) := by
  have hAll : ∀ n,n ≤ N → a n ≤ Real.exp (-(∑ j∈Finset.range n,p j)) := by
    intro n
    induction n with
    | zero => intro hn;simpa only [Finset.range_zero,Finset.sum_empty,neg_zero,Real.exp_zero] using h0
    | succ n ih =>
      intro hn
      have hp := ih (Nat.le_of_succ_le hn)
      have hs := hStep n (Nat.lt_of_succ_le hn)
      have he := Real.add_one_le_exp (-(p n))
      have hFactor : 1-p n ≤ Real.exp (-(p n)) := by linarith only [he]
      have hMul := mul_le_mul_of_nonneg_right hFactor (ha n)
      calc
        a (n+1) ≤ Real.exp (-(p n))*a n := by nlinarith only [hs,hMul]
        _ ≤ Real.exp (-(p n))*Real.exp (-(∑ j∈Finset.range n,p j)) :=
          mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le
        _ = Real.exp (-(∑ j∈Finset.range (n+1),p j)) := by
          rw [←Real.exp_add,Finset.sum_range_succ]
          congr 1
          ring
  exact hAll N le_rfl

end HarmonicMeasure.Approximation
namespace HarmonicMeasure.Heat
open MarkovProcess

theorem brownian_finite_annular_survival_exponential (d : ℕ) (hd : 3 ≤ d)
    (K : Set (Ambient d)) (hK : IsClosed K) (c : Ambient d) (N : ℕ)
    (R : ℕ → ℝ) (hR : ∀ n,n ≤ N → 0 < R n) (hRS : ∀ n,n < N → 4*R n ≤ R (n+1))
    (A : ℕ → Set (Ambient d)) (hA : ∀ n,n < N → IsCompact (A n))
    (hAK : ∀ n,n < N → A n⊆K) (hAball : ∀ n,n < N → A n⊆Metric.closedBall c (R n/4))
    (x : Ambient d) (hx : x∈Metric.ball c (R 0)) :
    (brownianMotionE x {ω | ContinuousPath.exitTime (Metric.ball c (R N)) ω < ContinuousPath.exitTime Kᶜ ω}).toReal ≤
      Real.exp (-(∑ j∈Finset.range N,
        ((newtonianCoefficient d*newtonianCapacityOn d (A j)/(ENNReal.ofReal (5*R j/4))^(d-2))/2).toReal)) := by
  let a : ℕ → ℝ := fun n =>
    (brownianMotionE x {ω | ContinuousPath.exitTime (Metric.ball c (R n)) ω < ContinuousPath.exitTime Kᶜ ω}).toReal
  let p : ℕ → ℝ := fun n =>
    ((newtonianCoefficient d*newtonianCapacityOn d (A n)/(ENNReal.ofReal (5*R n/4))^(d-2))/2).toReal
  have hR0le : ∀ n,n ≤ N → R 0 ≤ R n := by
    intro n
    induction n with
    | zero => intro hn;exact le_rfl
    | succ n ih =>
      intro hn
      have hp := ih (Nat.le_of_succ_le hn)
      have hs := hRS n (Nat.lt_of_succ_le hn)
      have hpos := hR n (Nat.le_of_succ_le hn)
      exact hp.trans (by linarith only [hs,hpos])
  have h0 : a 0 ≤ 1 := by
    have h := measure_mono (μ := brownianMotionE x)
      (subset_univ {ω | ContinuousPath.exitTime (Metric.ball c (R 0)) ω < ContinuousPath.exitTime Kᶜ ω})
    have h' := ENNReal.toReal_mono (measure_ne_top (brownianMotionE x) univ) h
    simpa only [measure_univ,ENNReal.toReal_one,a] using h'
  have hStep (n : ℕ) (hn : n < N) : a (n+1)+p n*a n ≤ a n := by
    have hxn : x∈Metric.ball c (R n) := Metric.ball_subset_ball (hR0le n hn.le) hx
    have hb := brownian_annular_survival_loss d hd K (A n) hK (hA n hn) (hAK n hn)
      c (hR n hn.le) (hRS n hn) (hAball n hn) x hxn
    have hp := annularCapacityFloor_ne_top d hd (A n) (hA n hn) (hR n hn.le)
    have h := ENNReal.toReal_mono (measure_ne_top (brownianMotionE x) _) hb
    rw [ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.mul_ne_top hp (measure_ne_top _ _)),
      ENNReal.toReal_mul] at h
    exact h
  exact finite_survival_le_exponential a p N (fun _ => ENNReal.toReal_nonneg) h0 hStep

theorem brownian_finite_capacity_band_crossing (d : ℕ) (hd : 3 ≤ d)
    (K : Set (Ambient d)) (hK : IsClosed K) (c : Ambient d) (N : ℕ)
    (R : ℕ → ℝ) (hR : ∀ n,n ≤ N → 0 < R n) (hRS : ∀ n,n < N → 4*R n ≤ R (n+1))
    (A : ℕ → Set (Ambient d)) (hA : ∀ n,n < N → IsCompact (A n))
    (hAK : ∀ n,n < N → A n⊆K) (hAball : ∀ n,n < N → A n⊆Metric.closedBall c (R n/4))
    (x : Ambient d) (hx : x∈Metric.ball c (R 0)) :
    (brownianMotionE x {ω | ContinuousPath.exitTime (Metric.ball c (R N)) ω < ContinuousPath.exitTime Kᶜ ω}).toReal ≤
      Real.exp (-annularSurvivalConstant d*
        ∑ j∈Finset.range N,(newtonianCapacityOn d (A j)).toReal/(R j)^(d-2)) := by
  have h := brownian_finite_annular_survival_exponential d hd K hK c N R hR hRS A hA hAK hAball x hx
  have hSum : (∑ j∈Finset.range N,
      ((newtonianCoefficient d*newtonianCapacityOn d (A j)/(ENNReal.ofReal (5*R j/4))^(d-2))/2).toReal)=
      ∑ j∈Finset.range N,annularSurvivalConstant d*(newtonianCapacityOn d (A j)).toReal/(R j)^(d-2) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact annularCapacityFloor_toReal d _ (hR j (Finset.mem_range.mp hj).le)
  rw [hSum] at h
  convert h using 1
  congr 1
  rw [Finset.mul_sum,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  ring


end HarmonicMeasure.Heat
