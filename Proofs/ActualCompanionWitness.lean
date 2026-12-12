module

public import FiniteWitnessBudget
public import HarmonicMeasure.ErgodicCompanion
public import HarmonicMeasure.PrefixTailDigits

@[expose] public section


/-! Finite witness estimates for a genuine stationary ergodic companion.
Actual one-step/cylinder probabilities come from the already proved Borel
prefix-tail comparison; actual SMB/Birkhoff give entropy rate. No entropy,
conditional probability, Brownian matching or dimension limit is assumed. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped BigOperators ENNReal Topology
namespace HarmonicMeasure.WitnessEntropy
open SelfSimilar Symbolic FractalGeometry
set_option maxHeartbeats 600000
variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

theorem actual_companion_witness_entropy_budget
    {ν rho : Measure (ℕ→I)} [IsProbabilityMeasure ν] [IsProbabilityMeasure rho]
    (hν : Ergodic shiftPlus ν) {a b : ℝ} (hTail : PrefixTailComparison ν rho a b)
    (ha : 0≤ a) (hb : 0< b)
    (w ell scale : I → ℝ) (fine : Finset I) (s C T k bandwidth : ℝ)
    (hw : ∀i,0≤ w i) (hwp : ∀i,w i≤ digitWeights rho i)
    (hs : 0≤ s) (hC : 0< C) (hT : 0≤ T) (hk : 0≤ k) (hBand : 0≤ bandwidth)
    (hFineEll : ∀i∈fine,ell i≤ T) (hCoarseEll : ∀i∉fine,ell i≤ k)
    (hScale : ∀i∈fine,0< scale i) (hFineMass : ∀i∈fine,w i≤ C*(scale i)^s)
    (hScaleLog : ∀i∈fine,ell i-bandwidth≤-Real.log (scale i)) :
    s*(∑i,digitWeights ν i*ell i)-s*k-s*T*b*(fine.sum (fun i => digitWeights rho i-w i))-
      s*bandwidth-|Real.log (b*C)|-Real.log 2-Real.log b≤ futureEntropy ν := by
  have hStep := hTail.one_step_bounds ha hb.le
  have hUpper : ∀i,digitWeights ν i≤ b*digitWeights rho i := by
    have h := digit_upper_of_one_step (digitWeights rho) b (fun x n => (hStep x n).2)
    exact h
  have hFinite := crossEntropy_fine_witness_budget (digitWeights rho) (digitWeights ν) w ell scale fine
    s b C T k bandwidth (digitWeights_nonnegative rho) (digitWeights_nonnegative ν) hw hwp
    (digitWeights_sum rho) (digitWeights_sum ν) hUpper hs hb hC hT hk hBand hFineEll hCoarseEll
    hScale hFineMass hScaleLog
  have hCyl := cylinder_upper_of_one_step (digitWeights rho) (digitWeights_nonnegative rho) hb.le
    (fun x n => (hStep x n).2)
  have hRate := entropy_lower_of_cylinder_upper hν (digitWeights rho) hb hCyl
  have hEq : crossEntropyFinite (digitWeights ν) (digitWeights rho)=crossEntropy ν (digitWeights rho) := by
    rw [crossEntropy_eq_digit_sum]
    rfl
  rw [hEq] at hFinite
  linarith only [hFinite,hRate]

theorem actual_companion_witness_mesh_lower
    {ν rho : Measure (ℕ→I)} [IsProbabilityMeasure ν] [IsProbabilityMeasure rho]
    {a b : ℝ} (hTail : PrefixTailComparison ν rho a b) (ha : 0≤ a) (hb : 0≤ b)
    (w ell : I → ℝ) (fine : Finset I) (n : ℝ)
    (hw : ∀i,0≤ w i) (hwp : ∀i,w i≤ digitWeights rho i)
    (hEll : ∀i,0≤ ell i) (hn : 0≤ n) (hFine : ∀i∈fine,n≤ ell i)
    (hOutside : ∀i∉fine,w i=0) :
    a*n*(∑i,w i)≤∑i,digitWeights ν i*ell i := by
  have hStep := hTail.one_step_bounds ha hb
  have hLower : ∀i,a*digitWeights rho i≤ digitWeights ν i :=
    digit_lower_of_one_step (digitWeights rho) a (fun x n => (hStep x n).1)
  exact mesh_lower_of_reweighted_witness (digitWeights rho) (digitWeights ν) w ell fine a n
    (digitWeights_nonnegative rho) (digitWeights_nonnegative ν) hw hwp hLower hEll hn hFine hOutside

end HarmonicMeasure.WitnessEntropy
