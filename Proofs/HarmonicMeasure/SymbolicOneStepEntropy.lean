module

public import HarmonicMeasure.SymbolicEntropyEstimate

@[expose] public section


/-!
# Actual one-step conditional probability bounds give the entropy-rate estimate

The premise is a raw inequality for actual adjacent prefix masses, including
zero cylinders. Product bounds and the first-digit marginal estimates are
proved, then the actual SMB/Birkhoff entropy-rate comparison is applied.
-/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal Topology
namespace HarmonicMeasure.Symbolic
open FractalGeometry
variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

theorem prefix_one_eq_digit (i : I) :
    {y : ℕ → I | PiNat.res y 1=PiNat.res (fun _ => i) 1}={y : ℕ → I | y 0=i} := by
  ext y
  simp [PiNat.res_succ,PiNat.res_zero]

theorem prefix_zero_eq_univ (x : ℕ → I) :
    {y : ℕ → I | PiNat.res y 0=PiNat.res x 0}=univ := by
  simp [PiNat.res_zero]

theorem cylinder_upper_of_one_step {ν : Measure (ℕ → I)} [IsProbabilityMeasure ν]
    (p : I → ℝ) (hp : ∀ i,0≤p i) {A : ℝ} (hA : 0≤A)
    (hstep : ∀ (x : ℕ → I) (n : ℕ),
      (ν {y | PiNat.res y (n+1)=PiNat.res x (n+1)}).toReal≤
        A*p (x n)*(ν {y | PiNat.res y n=PiNat.res x n}).toReal) :
    ∀ (x : ℕ → I) (n : ℕ),
      (ν {y | PiNat.res y n=PiNat.res x n}).toReal≤A^n*digitProduct p x n := by
  intro x n
  induction n with
  | zero => simp [prefix_zero_eq_univ,digitProduct]
  | succ n ih =>
    calc
      _ ≤ A*p (x n)*(ν {y | PiNat.res y n=PiNat.res x n}).toReal := hstep x n
      _ ≤ A*p (x n)*(A^n*digitProduct p x n) :=
        mul_le_mul_of_nonneg_left ih (mul_nonneg hA (hp _))
      _ = A^(n+1)*digitProduct p x (n+1) := by rw [digitProduct_succ];ring

theorem digit_lower_of_one_step {ν : Measure (ℕ → I)} [IsProbabilityMeasure ν]
    (p : I → ℝ) (a : ℝ)
    (hstep : ∀ (x : ℕ → I) (n : ℕ),
      a*p (x n)*(ν {y | PiNat.res y n=PiNat.res x n}).toReal≤
        (ν {y | PiNat.res y (n+1)=PiNat.res x (n+1)}).toReal) :
    ∀ i : I,a*p i≤(ν {y | y 0=i}).toReal := by
  intro i
  have h := hstep (fun _ => i) 0
  simpa only [prefix_one_eq_digit,prefix_zero_eq_univ,measure_univ,ENNReal.toReal_one,mul_one] using h

theorem digit_upper_of_one_step {ν : Measure (ℕ → I)} [IsProbabilityMeasure ν]
    (p : I → ℝ) (a : ℝ)
    (hstep : ∀ (x : ℕ → I) (n : ℕ),
      (ν {y | PiNat.res y (n+1)=PiNat.res x (n+1)}).toReal≤
        a*p (x n)*(ν {y | PiNat.res y n=PiNat.res x n}).toReal) :
    ∀ i : I,(ν {y | y 0=i}).toReal≤a*p i := by
  intro i
  have h := hstep (fun _ => i) 0
  simpa only [prefix_one_eq_digit,prefix_zero_eq_univ,measure_univ,ENNReal.toReal_one,mul_one] using h

/-- The literal entropy-rate estimate follows from the actual conditional
prefix bounds, with zero weights retained and no entropy premise. -/
theorem entropy_rate_lower_of_one_step_bounds
    {ν : Measure (ℕ → I)} [IsProbabilityMeasure ν] (hν : Ergodic shiftPlus ν)
    (p : I → ℝ) {ε : ℝ} (hε : 0≤ε) (hp : ∀ i,0≤p i) (hsum : ∑ i,p i=1)
    (hlo : ∀ (x : ℕ → I) (n : ℕ),
      (1-ε)*p (x n)*(ν {y | PiNat.res y n=PiNat.res x n}).toReal≤
        (ν {y | PiNat.res y (n+1)=PiNat.res x (n+1)}).toReal)
    (hhi : ∀ (x : ℕ → I) (n : ℕ),
      (ν {y | PiNat.res y (n+1)=PiNat.res x (n+1)}).toReal≤
        (1+ε)*p (x n)*(ν {y | PiNat.res y n=PiNat.res x n}).toReal) :
    (1-ε)*HarmonicMeasure.SelfSimilar.entropyNatural p-Real.log (1+ε)≤futureEntropy ν :=
  entropy_rate_lower_of_digit_and_cylinder_bounds hν p hε hp hsum
    (digit_lower_of_one_step p (1-ε) hlo)
    (cylinder_upper_of_one_step p hp (by linarith : 0≤1+ε) hhi)

end HarmonicMeasure.Symbolic
