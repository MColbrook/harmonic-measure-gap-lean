module

public import HarmonicMeasure.BrownianAnnularSurvival
public import HarmonicMeasure.SurvivalExponential

@[expose] public section


/-! The capacity-band crossing estimate, derived from actual stopped-event
Brownian probabilities. The constant and all survival events are explicit;
no stochastic recurrence or final exponential bound is assumed. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Approximation
open scoped ENNReal NNReal Topology BigOperators
namespace HarmonicMeasure.Heat
open MarkovProcess

theorem annularCapacityFloor_ne_top (d : ℕ) (hd : 3 ≤ d)
    (A : Set (Ambient d)) (hA : IsCompact A) {R : ℝ} (hR : 0 < R) :
    (newtonianCoefficient d*newtonianCapacityOn d A/(ENNReal.ofReal (5*R/4))^(d-2))/2≠⊤ := by
  obtain ⟨g,hfinite,_hregular,_hcarrier,_hmassEnergy,hmass,_hdata⟩ :=
    canonicalCapacitaryMeasure_source_data d hd A hA
  letI : IsFiniteMeasure (canonicalCapacitaryMeasure d hd A hA) := hfinite
  have hCapTop : newtonianCapacityOn d A≠⊤ := by
    rw [←hmass]
    exact measure_ne_top _ _
  apply ENNReal.div_ne_top _ (by norm_num)
  exact ENNReal.div_ne_top (ENNReal.mul_ne_top (newtonianCoefficient_ne_top d hd) hCapTop)
    (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (by positivity)).ne')

theorem brownian_annular_survival_exponential (d : ℕ) (hd : 3 ≤ d)
    (K : Set (Ambient d)) (hK : IsClosed K) (c : Ambient d)
    (R : ℕ → ℝ) (hR : ∀ n,0 < R n) (hRS : ∀ n,4*R n ≤ R (n+1))
    (A : ℕ → Set (Ambient d)) (hA : ∀ n,IsCompact (A n))
    (hAK : ∀ n,A n⊆K) (hAball : ∀ n,A n⊆Metric.closedBall c (R n/4))
    (x : Ambient d) (hx : x∈Metric.ball c (R 0)) (N : ℕ) :
    (brownianMotionE x {ω | ContinuousPath.exitTime (Metric.ball c (R N)) ω < ContinuousPath.exitTime Kᶜ ω}).toReal ≤
      Real.exp (-(∑ j∈Finset.range N,
        ((newtonianCoefficient d*newtonianCapacityOn d (A j)/(ENNReal.ofReal (5*R j/4))^(d-2))/2).toReal)) := by
  let a : ℕ → ℝ := fun n =>
    (brownianMotionE x {ω | ContinuousPath.exitTime (Metric.ball c (R n)) ω < ContinuousPath.exitTime Kᶜ ω}).toReal
  let p : ℕ → ℝ := fun n =>
    ((newtonianCoefficient d*newtonianCapacityOn d (A n)/(ENNReal.ofReal (5*R n/4))^(d-2))/2).toReal
  have hMono : Monotone R := monotone_nat_of_le_succ (fun n => by linarith only [hR n,hRS n])
  have h0 : a 0 ≤ 1 := by
    have h := measure_mono (μ := brownianMotionE x)
      (subset_univ {ω | ContinuousPath.exitTime (Metric.ball c (R 0)) ω < ContinuousPath.exitTime Kᶜ ω})
    have h' := ENNReal.toReal_mono (measure_ne_top (brownianMotionE x) univ) h
    simpa only [measure_univ,ENNReal.toReal_one,a] using h'
  have hStep (n : ℕ) : a (n+1)+p n*a n ≤ a n := by
    have hxn : x∈Metric.ball c (R n) := Metric.ball_subset_ball (hMono (Nat.zero_le n)) hx
    have hb := brownian_annular_survival_loss d hd K (A n) hK (hA n) (hAK n)
      c (hR n) (hRS n) (hAball n) x hxn
    have hp := annularCapacityFloor_ne_top d hd (A n) (hA n) (hR n)
    have h := ENNReal.toReal_mono (measure_ne_top (brownianMotionE x) _) hb
    rw [ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.mul_ne_top hp (measure_ne_top _ _)),
      ENNReal.toReal_mul] at h
    exact h
  exact survival_le_exponential a p (fun _ => ENNReal.toReal_nonneg) h0 hStep N

def annularSurvivalConstant (d : ℕ) : ℝ :=
  (newtonianCoefficient d).toReal/(2*(5/4 : ℝ)^(d-2))

theorem annularSurvivalConstant_pos (d : ℕ) (hd : 3 ≤ d) : 0 < annularSurvivalConstant d := by
  apply div_pos _ (by positivity)
  exact ENNReal.toReal_pos (newtonianCoefficient_pos d).ne' (newtonianCoefficient_ne_top d hd)

theorem annularCapacityFloor_toReal (d : ℕ) (A : Set (Ambient d)) {R : ℝ} (hR : 0 < R) :
    ((newtonianCoefficient d*newtonianCapacityOn d A/(ENNReal.ofReal (5*R/4))^(d-2))/2).toReal=
      annularSurvivalConstant d*(newtonianCapacityOn d A).toReal/R^(d-2) := by
  rw [ENNReal.toReal_div,ENNReal.toReal_div,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 5*R/4)]
  norm_num only [ENNReal.toReal_ofNat]
  unfold annularSurvivalConstant
  have hRpow : R^(d-2)≠0 := pow_ne_zero _ hR.ne'
  have h5pow : (5/4 : ℝ)^(d-2)≠0 := pow_ne_zero _ (by norm_num)
  rw [show 5*R/4=(5/4 : ℝ)*R by ring,mul_pow]
  field_simp

theorem brownian_capacity_band_crossing (d : ℕ) (hd : 3 ≤ d)
    (K : Set (Ambient d)) (hK : IsClosed K) (c : Ambient d)
    (R : ℕ → ℝ) (hR : ∀ n,0 < R n) (hRS : ∀ n,4*R n ≤ R (n+1))
    (A : ℕ → Set (Ambient d)) (hA : ∀ n,IsCompact (A n))
    (hAK : ∀ n,A n⊆K) (hAball : ∀ n,A n⊆Metric.closedBall c (R n/4))
    (x : Ambient d) (hx : x∈Metric.ball c (R 0)) (N : ℕ) :
    (brownianMotionE x {ω | ContinuousPath.exitTime (Metric.ball c (R N)) ω < ContinuousPath.exitTime Kᶜ ω}).toReal ≤
      Real.exp (-annularSurvivalConstant d*
        ∑ j∈Finset.range N,(newtonianCapacityOn d (A j)).toReal/(R j)^(d-2)) := by
  have h := brownian_annular_survival_exponential d hd K hK c R hR hRS A hA hAK hAball x hx N
  simp_rw [annularCapacityFloor_toReal d _ (hR _)] at h
  convert h using 1
  congr 1
  rw [Finset.mul_sum,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  ring

end HarmonicMeasure.Heat
