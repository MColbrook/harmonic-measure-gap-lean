module

public import HarmonicMeasure.SelfSimilarErgodicDimension

@[expose] public section


/-!
# Actual entropy rate lower bound from actual cylinder probabilities

The product upper bound is an explicit measure premise, not an entropy-rate
premise. Genuine one-sided SMB and Birkhoff derive the rate comparison.
Zero reference probabilities are allowed: positive actual prefix masses
force the encountered digits to have positive reference probabilities.
-/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal Topology
namespace HarmonicMeasure.Symbolic
open FractalGeometry
variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

def digitProduct (p : I → ℝ) (x : ℕ → I) (n : ℕ) : ℝ :=
  ∏ k∈Finset.range n,p (x k)

def digitLog (p : I → ℝ) (x : ℕ → I) : ℝ := -Real.log (p (x 0))

def crossEntropy (ν : Measure (ℕ → I)) (p : I → ℝ) : ℝ := ∫ x,digitLog p x ∂ν

def upperInformation (A : ℝ) (p : I → ℝ) (x : ℕ → I) (n : ℕ) : ℝ :=
  -Real.log (A^n*digitProduct p x n)/(n : ℝ)

theorem digitLog_integrable (ν : Measure (ℕ → I)) [IsFiniteMeasure ν] (p : I → ℝ) :
    Integrable (digitLog p) ν := by
  have hm : Measurable (digitLog p) :=
    (measurable_of_countable (fun i : I => -Real.log (p i))).comp (measurable_pi_apply 0)
  apply Integrable.of_bound hm.aestronglyMeasurable (∑ i : I,‖-Real.log (p i)‖)
  exact ae_of_all _ fun x => Finset.single_le_sum (s := Finset.univ)
    (f := fun i : I => ‖-Real.log (p i)‖) (fun i _ => norm_nonneg _) (Finset.mem_univ (x 0))

theorem digitProduct_succ (p : I → ℝ) (x : ℕ → I) (n : ℕ) :
    digitProduct p x (n+1)=digitProduct p x n*p (x n) := by
  simp only [digitProduct,Finset.prod_range_succ]

theorem log_digitProduct (p : I → ℝ) (x : ℕ → I) (hp : ∀ k,0<p (x k)) (n : ℕ) :
    Real.log (digitProduct p x n)=∑ k∈Finset.range n,Real.log (p (x k)) := by
  have hpos (j : ℕ) : 0<digitProduct p x j := Finset.prod_pos fun k _ => hp k
  induction n with
  | zero => simp [digitProduct]
  | succ n ih =>
    rw [digitProduct_succ,Real.log_mul (hpos n).ne' (hp n).ne',ih,Finset.sum_range_succ]

theorem upperInformation_eq_birkhoff {A : ℝ} (hA : 0<A) (p : I → ℝ)
    (x : ℕ → I) (hp : ∀ k,0<p (x k)) {n : ℕ} (hn : 1≤n) :
    upperInformation A p x n = birkhoffAverage ℝ shiftPlus (digitLog p) n x-Real.log A := by
  have hnR : (n : ℝ)≠0 := by exact_mod_cast (Nat.ne_zero_of_lt hn)
  have hprod : 0<digitProduct p x n := Finset.prod_pos fun k _ => hp k
  rw [upperInformation,Real.log_mul (pow_pos hA n).ne' hprod.ne',Real.log_pow,
    log_digitProduct p x hp n]
  simp only [birkhoffAverage,birkhoffSum,digitLog,iterate_shiftPlus_apply,
    zero_add,Finset.sum_neg_distrib,smul_eq_mul]
  field_simp [hnR]
  <;> ring

/-- Cross-entropy minus the actual multiplicative error is a lower bound for
actual entropy rate. This includes reference vectors with zero entries. -/
theorem entropy_lower_of_cylinder_upper {ν : Measure (ℕ → I)} [IsProbabilityMeasure ν]
    (hν : Ergodic shiftPlus ν) (p : I → ℝ) {A : ℝ} (hA : 0<A)
    (hbound : ∀ (x : ℕ → I) (n : ℕ),
      (ν {y | PiNat.res y n=PiNat.res x n}).toReal≤A^n*digitProduct p x n) :
    crossEntropy ν p-Real.log A≤futureEntropy ν := by
  have hb := FractalGeometry.Ergodic.birkhoff_ergodic hν (digitLog_integrable ν p)
  have hall : ∀ᵐ x ∂ν, crossEntropy ν p-Real.log A≤futureEntropy ν := by
    filter_upwards [oneSided_smb hν,hb,ae_prefix_mass_pos (ν := ν)] with x hsmb hbir hmass
    have hprod (n : ℕ) : 0<digitProduct p x n := by
      have hh : 0<A^n*digitProduct p x n := (hmass n).trans_le (hbound x n)
      exact pos_of_mul_pos_right hh (pow_pos hA n).le
    have hp (k : ℕ) : 0<p (x k) := by
      have hh := hprod (k+1)
      rw [digitProduct_succ] at hh
      exact pos_of_mul_pos_right hh (hprod k).le
    have hupper : Tendsto (upperInformation A p x) atTop (𝓝 (crossEntropy ν p-Real.log A)) := by
      apply (hbir.sub_const (Real.log A)).congr'
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      exact (upperInformation_eq_birkhoff hA p x hp hn).symm
    apply le_of_tendsto_of_tendsto hupper hsmb
    apply Filter.Eventually.of_forall
    intro n
    have hl := Real.log_le_log (hmass n) (hbound x n)
    exact mul_le_mul_of_nonneg_right (neg_le_neg hl) (inv_nonneg.mpr (Nat.cast_nonneg n))
  obtain ⟨_,h⟩ := hall.exists
  exact h

end HarmonicMeasure.Symbolic
