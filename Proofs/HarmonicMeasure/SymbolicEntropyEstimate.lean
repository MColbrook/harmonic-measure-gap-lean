module

public import HarmonicMeasure.SymbolicEntropyLower
public import HarmonicMeasure.SelfSimilarEntropy

@[expose] public section


/-!
# The manuscript entropy-rate lower estimate, including zero digit weights

Finite reference weights are nonnegative and sum to one. The actual stationary
digit marginals and the actual cylinder-product bound are explicit measure
inputs; entropy-rate convergence is derived by SMB/Birkhoff in the imported
proof, not an input. All logarithms in this module are natural; dividing both
entropy and Lyapunov by log 2 gives the manuscript's identical quotient.
-/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal Topology
namespace HarmonicMeasure.Symbolic
open FractalGeometry
variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

theorem crossEntropy_eq_digit_sum (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (p : I → ℝ) :
    crossEntropy ν p=∑ i : I,(ν {x | x 0=i}).toReal*(-Real.log (p i)) := by
  let ev : (ℕ → I) → I := fun x => x 0
  let f : I → ℝ := fun i => -Real.log (p i)
  have hev : Measurable ev := measurable_pi_apply 0
  have hf : Measurable f := measurable_of_countable _
  have hfi : Integrable f (ν.map ev) := by
    apply Integrable.of_bound hf.aestronglyMeasurable (∑ i : I,‖f i‖)
    exact ae_of_all _ fun i => Finset.single_le_sum (fun j _ => norm_nonneg (f j)) (Finset.mem_univ i)
  calc
    crossEntropy ν p=∫ i,f i ∂ν.map ev :=
      (integral_map hev.aemeasurable hf.aestronglyMeasurable).symm
    _ = ∑ i : I,(ν.map ev).real {i} • f i := integral_fintype hfi
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [measureReal_def,Measure.map_apply hev (measurableSet_singleton i)]
      rfl

theorem crossEntropy_lower_of_digit_lower (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (p : I → ℝ) (ε : ℝ) (hp : ∀ i,0≤p i) (hsum : ∑ i,p i=1)
    (hlo : ∀ i,(1-ε)*p i≤(ν {x | x 0=i}).toReal) :
    (1-ε)*HarmonicMeasure.SelfSimilar.entropyNatural p≤crossEntropy ν p := by
  rw [crossEntropy_eq_digit_sum,HarmonicMeasure.SelfSimilar.entropyNatural,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hple : p i≤1 := by
    have h := Finset.single_le_sum (s := Finset.univ) (f := p)
      (fun j _ => hp j) (Finset.mem_univ i)
    simpa only [hsum] using h
  have hlog : 0≤-Real.log (p i) := neg_nonneg.mpr (Real.log_nonpos (hp i) hple)
  have h := mul_le_mul_of_nonneg_right (hlo i) hlog
  convert h using 1 <;> ring

/-- The actual entropy rate bound at manuscript line784. Zero reference
weights are retained and no conditional entropy or SMB limit is assumed. -/
theorem entropy_rate_lower_of_digit_and_cylinder_bounds
    {ν : Measure (ℕ → I)} [IsProbabilityMeasure ν] (hν : Ergodic shiftPlus ν)
    (p : I → ℝ) {ε : ℝ} (hε : 0≤ε) (hp : ∀ i,0≤p i) (hsum : ∑ i,p i=1)
    (hlo : ∀ i,(1-ε)*p i≤(ν {x | x 0=i}).toReal)
    (hbound : ∀ (x : ℕ → I) (n : ℕ),
      (ν {y | PiNat.res y n=PiNat.res x n}).toReal≤(1+ε)^n*digitProduct p x n) :
    (1-ε)*HarmonicMeasure.SelfSimilar.entropyNatural p-Real.log (1+ε)≤futureEntropy ν := by
  have hc := crossEntropy_lower_of_digit_lower ν p ε hp hsum hlo
  have hr := entropy_lower_of_cylinder_upper hν p (by linarith : 0<1+ε) hbound
  linarith

end HarmonicMeasure.Symbolic
