module

public import HarmonicMeasure.SelfSimilarLyapunov
public import HarmonicMeasure.SelfSimilarDimension

@[expose] public section


/-!
# Actual Euclidean/metric exact dimension of an ergodic similarity coding law

The prefix limits are proved from actual one-sided SMB and Birkhoff for the
actual variable contraction products. Ball/cylinder interpolation supplies
the physical ball limit and canonical upper Hausdorff dimension. No entropy
limit, exact-dimensionality formula or lower/upper dimension bound is an
extra input. This does not construct an equilibrium coding law or prove the
capacity and energy approximation clauses of manuscript Theorem 1.3.
-/
noncomputable section
open Filter Set Function MeasureTheory
open scoped NNReal ENNReal Topology
namespace HarmonicMeasure.Symbolic
open FractalGeometry
variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

theorem futureEntropy_nonnegative {ν : Measure (ℕ → I)} [IsProbabilityMeasure ν]
    (hν : Ergodic shiftPlus ν) : 0 ≤ futureEntropy ν := by
  obtain ⟨x,hx⟩ := (oneSided_smb hν).exists
  apply ge_of_tendsto hx
  apply Filter.Eventually.of_forall
  intro n
  have hm : ν {y | PiNat.res y n=PiNat.res x n}≤1 := by
    simpa only [measure_univ] using
      (measure_mono (subset_univ {y | PiNat.res y n=PiNat.res x n}) :
        ν {y | PiNat.res y n=PiNat.res x n}≤ν univ)
  have hmR : (ν {y | PiNat.res y n=PiNat.res x n}).toReal≤1 :=
    by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hm
  have hl := Real.log_nonpos (ENNReal.toReal_nonneg) hmR
  exact div_nonneg (neg_nonneg.mpr hl) (Nat.cast_nonneg n)

end HarmonicMeasure.Symbolic
namespace HarmonicMeasure.SelfSimilar.SimilaritySystem
open FractalGeometry HarmonicMeasure.Symbolic
variable {I X : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
variable [MetricSpace X] [Nontrivial X]
variable (S : SimilaritySystem I X)

/-- Actual SMB and Birkhoff give the full variable-product prefix quotient limit. -/
theorem ae_prefix_dimension_limit {ν : Measure (ℕ → I)} [IsProbabilityMeasure ν]
    (hν : Ergodic shiftPlus ν) :
    ∀ᵐ x ∂ν, (∀ n : ℕ, 0<(ν {y | PiNat.res y n=PiNat.res x n}).toReal) ∧
      Tendsto (fun n : ℕ => Real.log (ν {y | PiNat.res y n=PiNat.res x n}).toReal /
        Real.log (S.wordRadius x n)) atTop (𝓝 (futureEntropy ν/S.lyapunov ν)) := by
  filter_upwards [oneSided_smb hν,S.ae_log_wordRadius_limit hν,ae_prefix_mass_pos (ν := ν)]
    with x hmass hradius hpos
  refine ⟨hpos, ?_⟩
  have hdiv := hmass.div hradius (S.lyapunov_pos ν).ne'
  apply hdiv.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hnR : (n : ℝ)≠0 := by exact_mod_cast (Nat.ne_zero_of_lt hn)
  have hfirst : S.wordRadius x 1<1 := by
    rw [S.wordRadius_succ x 0,S.wordRadius_zero,mul_one]
    exact_mod_cast S.contracting (x 0)
  have hsmall : S.wordRadius x n<1 := (S.wordRadius_antitone x hn).trans_lt hfirst
  have hlog : Real.log (S.wordRadius x n)≠0 := (Real.log_neg (S.wordRadius_pos x n) hsmall).ne
  change (-Real.log (ν {y | PiNat.res y n=PiNat.res x n}).toReal/(n : ℝ)) /
    (-Real.log (S.wordRadius x n)/(n : ℝ)) =
      Real.log (ν {y | PiNat.res y n=PiNat.res x n}).toReal/Real.log (S.wordRadius x n)
  field_simp [hnR,hlog]
  <;> ring

variable [CompleteSpace X] [TopologicalSpace I] [DiscreteTopology I] [BorelSpace I]
variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- Genuine coded probability is exact dimensional with the actual entropy/Lyapunov value. -/
theorem exists_ergodic_coded_dimension {ν : Measure (ℕ → I)} [IsProbabilityMeasure ν]
    (hν : Ergodic shiftPlus ν) :
    ∃ s : NNReal, (s : ℝ)=futureEntropy ν/S.lyapunov ν ∧
      HarmonicMeasure.IsExactDimensional (S.codedMeasure ν) s ∧
      HarmonicMeasure.upperHausdorffDim (S.codedMeasure ν)=(s : ℝ≥0∞) := by
  let s : NNReal := ⟨futureEntropy ν/S.lyapunov ν,
    div_nonneg (futureEntropy_nonnegative hν) (S.lyapunov_pos ν).le⟩
  have hp := S.ae_prefix_dimension_limit hν
  have he := S.codedMeasure_isExactDimensional_of_prefix_limits ν s hp
  exact ⟨s,rfl,he,he.upperHausdorffDim_eq⟩

/-- The canonical upper Hausdorff dimension is the literal real entropy/Lyapunov quotient. -/
theorem upperHausdorffDim_codedMeasure_ergodic {ν : Measure (ℕ → I)} [IsProbabilityMeasure ν]
    (hν : Ergodic shiftPlus ν) :
    (HarmonicMeasure.upperHausdorffDim (S.codedMeasure ν)).toReal =
      futureEntropy ν/S.lyapunov ν := by
  obtain ⟨s,hs,_,hd⟩ := S.exists_ergodic_coded_dimension hν
  rw [hd]
  simpa only [ENNReal.coe_toReal] using hs

end HarmonicMeasure.SelfSimilar.SimilaritySystem
