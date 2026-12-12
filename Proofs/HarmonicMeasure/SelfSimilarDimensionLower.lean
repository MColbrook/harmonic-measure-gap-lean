module

public import HarmonicMeasure.SymbolicOneStepEntropy
public import HarmonicMeasure.SelfSimilarDensityDimension

@[expose] public section


/-!
# Actual physical dimension lower estimate from actual one-step mass bounds

The entropy rate, positive Lyapunov exponent, physical exact dimensionality,
and canonical upper Hausdorff dimension are all proved by the imported
SMB/Birkhoff and physical interpolation chain. Only the actual measure
comparison/one-step inequalities remain explicit inputs. In particular no
nonnegativity premise is added for the displayed lower-bound numerator.
-/
noncomputable section
open Filter Set Function MeasureTheory
open scoped NNReal ENNReal Topology
namespace HarmonicMeasure.SelfSimilar.SimilaritySystem
open FractalGeometry HarmonicMeasure.Symbolic
variable {I X : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
variable [MetricSpace X] [Nontrivial X]
variable (S : SimilaritySystem I X)

def referenceLyapunov (p : I → ℝ) : ℝ :=
  ∑ i : I,p i*(-Real.log (Dilation.ratio (S.maps i) : ℝ))

theorem lyapunov_upper_of_digit_upper {ν : Measure (ℕ → I)} [IsProbabilityMeasure ν]
    (p : I → ℝ) (ε : ℝ)
    (hhi : ∀ i,(ν {x | x 0=i}).toReal≤(1+ε)*p i) :
    S.lyapunov ν≤(1+ε)*S.referenceLyapunov p := by
  rw [S.lyapunov_eq_digit_sum,referenceLyapunov,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  dsimp only [digitMass]
  have hp : 0<(Dilation.ratio (S.maps i) : ℝ) := by exact_mod_cast Dilation.ratio_pos (S.maps i)
  have hq : (Dilation.ratio (S.maps i) : ℝ)≤1 := by exact_mod_cast (S.contracting i).le
  have hlog : 0≤-Real.log (Dilation.ratio (S.maps i) : ℝ) :=
    neg_nonneg.mpr (Real.log_nonpos hp.le hq)
  have hm := mul_le_mul_of_nonneg_right (hhi i) hlog
  convert hm using 1 <;> ring

variable [CompleteSpace X] [TopologicalSpace I] [DiscreteTopology I] [BorelSpace I]
variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- The actual entropy/Lyapunov quotient satisfies the manuscript estimate,
including negative lower-bound numerators and zero reference digit weights. -/
theorem entropy_lyapunov_lower_of_one_step
    {ν : Measure (ℕ → I)} [IsProbabilityMeasure ν] (hν : Ergodic shiftPlus ν)
    (p : I → ℝ) {ε : ℝ} (hε : 0≤ε) (hp : ∀ i,0≤p i) (hsum : ∑ i,p i=1)
    (hlo : ∀ (x : ℕ → I) (n : ℕ),
      (1-ε)*p (x n)*(ν {y | PiNat.res y n=PiNat.res x n}).toReal≤
        (ν {y | PiNat.res y (n+1)=PiNat.res x (n+1)}).toReal)
    (hhi : ∀ (x : ℕ → I) (n : ℕ),
      (ν {y | PiNat.res y (n+1)=PiNat.res x (n+1)}).toReal≤
        (1+ε)*p (x n)*(ν {y | PiNat.res y n=PiNat.res x n}).toReal) :
    ((1-ε)*HarmonicMeasure.SelfSimilar.entropyNatural p-Real.log (1+ε)) /
      ((1+ε)*S.referenceLyapunov p)≤futureEntropy ν/S.lyapunov ν := by
  have hEnt := entropy_rate_lower_of_one_step_bounds hν p hε hp hsum hlo hhi
  have hLy := S.lyapunov_upper_of_digit_upper p ε (digit_upper_of_one_step p (1+ε) hhi)
  have hDen : 0<(1+ε)*S.referenceLyapunov p := (S.lyapunov_pos ν).trans_le hLy
  apply (div_le_iff₀ hDen).mpr
  calc
    _ ≤ futureEntropy ν := hEnt
    _ = (futureEntropy ν/S.lyapunov ν)*S.lyapunov ν := (div_mul_cancel₀ _ (S.lyapunov_pos ν).ne').symm
    _ ≤ (futureEntropy ν/S.lyapunov ν)*((1+ε)*S.referenceLyapunov p) :=
      mul_le_mul_of_nonneg_left hLy (div_nonneg (futureEntropy_nonnegative hν) (S.lyapunov_pos ν).le)

/-- The displayed estimate bounds the canonical dimension of the genuine coded measure. -/
theorem physical_dimension_lower_of_one_step
    {ν : Measure (ℕ → I)} [IsProbabilityMeasure ν] (hν : Ergodic shiftPlus ν)
    (p : I → ℝ) {ε : ℝ} (hε : 0≤ε) (hp : ∀ i,0≤p i) (hsum : ∑ i,p i=1)
    (hlo : ∀ (x : ℕ → I) (n : ℕ),
      (1-ε)*p (x n)*(ν {y | PiNat.res y n=PiNat.res x n}).toReal≤
        (ν {y | PiNat.res y (n+1)=PiNat.res x (n+1)}).toReal)
    (hhi : ∀ (x : ℕ → I) (n : ℕ),
      (ν {y | PiNat.res y (n+1)=PiNat.res x (n+1)}).toReal≤
        (1+ε)*p (x n)*(ν {y | PiNat.res y n=PiNat.res x n}).toReal) :
    ((1-ε)*HarmonicMeasure.SelfSimilar.entropyNatural p-Real.log (1+ε)) /
      ((1+ε)*S.referenceLyapunov p)≤
        (HarmonicMeasure.upperHausdorffDim (S.codedMeasure ν)).toReal := by
  rw [S.upperHausdorffDim_codedMeasure_ergodic hν]
  exact S.entropy_lyapunov_lower_of_one_step hν p hε hp hsum hlo hhi

end HarmonicMeasure.SelfSimilar.SimilaritySystem
