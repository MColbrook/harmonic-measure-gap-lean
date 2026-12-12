module

public import HarmonicMeasure.OneSidedSMB
public import HarmonicMeasure.SelfSimilarScales

@[expose] public section


/-!
# Actual word products, Birkhoff and the genuine Lyapunov exponent

Birkhoff is applied to the actual coordinate observable -log(ratio of map_i).
The resulting exponent is an actual integral and a proved finite marginal
sum. Positivity is derived from strict contraction and probability mass.
-/
noncomputable section
open Filter Set Function MeasureTheory
open scoped NNReal ENNReal Topology
namespace HarmonicMeasure.SelfSimilar.SimilaritySystem
open FractalGeometry
variable {I X : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
variable [MetricSpace X] [Nontrivial X]
variable (S : SimilaritySystem I X)

def logContraction (x : ℕ → I) : ℝ := -Real.log (Dilation.ratio (S.maps (x 0)) : ℝ)

def lyapunov (ν : Measure (ℕ → I)) : ℝ := ∫ x, S.logContraction x ∂ν

def digitMass (ν : Measure (ℕ → I)) (i : I) : ℝ := (ν {x | x 0=i}).toReal

theorem logContraction_pos (x : ℕ → I) : 0 < S.logContraction x := by
  have hp : 0 < (Dilation.ratio (S.maps (x 0)) : ℝ) := by exact_mod_cast Dilation.ratio_pos (S.maps (x 0))
  have hq : (Dilation.ratio (S.maps (x 0)) : ℝ)<1 := by exact_mod_cast S.contracting (x 0)
  exact neg_pos.mpr (Real.log_neg hp hq)

theorem logContraction_integrable (ν : Measure (ℕ → I)) [IsFiniteMeasure ν] :
    Integrable S.logContraction ν := by
  have hm : Measurable S.logContraction :=
    (measurable_of_countable (fun i : I => -Real.log (Dilation.ratio (S.maps i) : ℝ))).comp
      (measurable_pi_apply 0)
  apply Integrable.of_bound hm.aestronglyMeasurable
    (∑ i : I, ‖-Real.log (Dilation.ratio (S.maps i) : ℝ)‖)
  apply ae_of_all
  intro x
  exact Finset.single_le_sum (s := Finset.univ)
    (f := fun i : I => ‖-Real.log (Dilation.ratio (S.maps i) : ℝ)‖)
    (fun i _ => norm_nonneg _) (Finset.mem_univ (x 0))

theorem lyapunov_pos (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν] : 0 < S.lyapunov ν := by
  unfold lyapunov
  rw [integral_pos_iff_support_of_nonneg (fun x => (S.logContraction_pos x).le)
    (S.logContraction_integrable ν)]
  have hs : Function.support S.logContraction = univ := by
    ext x
    simp only [Function.mem_support,mem_univ,iff_true]
    exact (S.logContraction_pos x).ne'
  rw [hs,measure_univ]
  norm_num

theorem log_wordRadius (x : ℕ → I) (n : ℕ) :
    Real.log (S.wordRadius x n) =
      ∑ k ∈ Finset.range n, Real.log (Dilation.ratio (S.maps (x k)) : ℝ) := by
  induction n with
  | zero => simp [S.wordRadius_zero]
  | succ n ih =>
    rw [S.wordRadius_succ,Real.log_mul
      (by exact_mod_cast (Dilation.ratio_ne_zero (S.maps (x n))))
      (S.wordRadius_pos x n).ne',ih,Finset.sum_range_succ]
    ring

theorem log_wordRadius_birkhoff (x : ℕ → I) (n : ℕ) :
    -Real.log (S.wordRadius x n)/(n : ℝ) =
      birkhoffAverage ℝ shiftPlus S.logContraction n x := by
  rw [S.log_wordRadius]
  simp [birkhoffAverage,birkhoffSum,logContraction,iterate_shiftPlus_apply,
    div_eq_mul_inv,Finset.sum_neg_distrib,mul_comm]

theorem ae_log_wordRadius_limit {ν : Measure (ℕ → I)} [IsProbabilityMeasure ν]
    (hν : Ergodic shiftPlus ν) :
    ∀ᵐ x ∂ν, Tendsto (fun n : ℕ => -Real.log (S.wordRadius x n)/(n : ℝ))
      atTop (𝓝 (S.lyapunov ν)) := by
  have h := FractalGeometry.Ergodic.birkhoff_ergodic hν (S.logContraction_integrable ν)
  simpa only [S.log_wordRadius_birkhoff,lyapunov] using h

theorem lyapunov_eq_digit_sum (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν] :
    S.lyapunov ν = ∑ i : I, digitMass ν i * (-Real.log (Dilation.ratio (S.maps i) : ℝ)) := by
  let ev : (ℕ → I) → I := fun x => x 0
  let f : I → ℝ := fun i => -Real.log (Dilation.ratio (S.maps i) : ℝ)
  have hev : Measurable ev := measurable_pi_apply 0
  have hf : Measurable f := measurable_of_countable _
  have hfi : Integrable f (ν.map ev) := by
    apply Integrable.of_bound hf.aestronglyMeasurable (∑ i : I, ‖f i‖)
    exact ae_of_all _ fun i => Finset.single_le_sum
      (fun j _ => norm_nonneg (f j)) (Finset.mem_univ i)
  calc
    S.lyapunov ν = ∫ i, f i ∂ν.map ev :=
      (integral_map hev.aemeasurable hf.aestronglyMeasurable).symm
    _ = ∑ i : I, (ν.map ev).real {i} • f i := integral_fintype hfi
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [measureReal_def,Measure.map_apply hev (measurableSet_singleton i)]
      rfl

end HarmonicMeasure.SelfSimilar.SimilaritySystem
