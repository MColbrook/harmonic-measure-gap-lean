module

public import HarmonicMeasure.RestrictionMass
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

@[expose] public section


/-! Genuine all-centres, all-radii growth for sigma=mu conditioned on F.
The original exact unit-coefficient local ball bound is used only at centres
in F. The doubling-ball argument and large-radius probability bound derive
the uniform finite real constant required by the dyadic construction. -/
noncomputable section
open Filter Set Function MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory
namespace HarmonicMeasure.Approximation
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

 theorem exists_cond_global_ball_growth (μ : Measure X) [IsFiniteMeasure μ]
    (F : Set X) (hF : MeasurableSet F) (hFmass : μ F≠0)
    (s R : ℝ) (hs : 0<s) (hR : 0<R)
    (hg : ∀ y∈F,∀ r : ℝ,0<r → r<R → μ (Metric.ball y r)≤(ENNReal.ofReal r)^s) :
    ∃ C : ℝ,0<C ∧ ∀ x r,0<r →
      ProbabilityTheory.cond μ F (Metric.ball x r)≤ENNReal.ofReal (C*r^s) := by
  letI : IsProbabilityMeasure (ProbabilityTheory.cond μ F) := source_cond_isProbabilityMeasure μ F hFmass
  let A : ENNReal := (μ F)⁻¹*(2 : ENNReal)^s
  let D : ENNReal := (ENNReal.ofReal (R/2))^s
  let B : ENNReal := D⁻¹
  have hRhalf : 0<R/2 := half_pos hR
  have hDpos : 0<D := by
    dsimp only [D]
    rw [ENNReal.ofReal_rpow_of_pos hRhalf]
    exact ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hRhalf s)
  have hDtop : D≠∞ := by
    dsimp only [D]
    rw [ENNReal.ofReal_rpow_of_pos hRhalf]
    exact ENNReal.ofReal_ne_top
  have hAtop : A≠∞ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hFmass)
    (ENNReal.rpow_ne_top_of_nonneg hs.le (by norm_num))
  have hBtop : B≠∞ := ENNReal.inv_ne_top.mpr hDpos.ne'
  have hKtop : A+B≠∞ := ENNReal.add_ne_top.mpr ⟨hAtop,hBtop⟩
  have hAK : A≤A+B := le_add_right le_rfl
  have hBK : B≤A+B := le_add_left le_rfl
  let C : ℝ := (A+B).toReal+1
  have hC : 0<C := by dsimp only [C];positivity
  have hKC : A+B≤ENNReal.ofReal C := by
    rw [←ENNReal.ofReal_toReal hKtop]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [C]
    linarith
  refine ⟨C,hC,?_⟩
  intro x r hr
  have hlocal : ProbabilityTheory.cond μ F (Metric.ball x r)≤(A+B)*(ENNReal.ofReal r)^s := by
    by_cases hrsmall : r<R/2
    · by_cases hS : (F∩Metric.ball x r).Nonempty
      · obtain ⟨y,hyF,hyball⟩ := hS
        have hsubset : F∩Metric.ball x r⊆Metric.ball y (2*r) := by
          intro z hz
          have ht := dist_triangle z x y
          have hy : dist y x<r := hyball
          have hz : dist z x<r := hz.2
          rw [dist_comm x y] at ht
          change dist z y<2*r
          linarith
        have hm : μ (F∩Metric.ball x r)≤(2 : ENNReal)^s*(ENNReal.ofReal r)^s := by
          have hb := (measure_mono hsubset).trans (hg y hyF (2*r) (by positivity) (by linarith))
          have he : (ENNReal.ofReal (2*r))^s=(2 : ENNReal)^s*(ENNReal.ofReal r)^s := by
            rw [ENNReal.ofReal_mul (by norm_num),ENNReal.mul_rpow_of_nonneg _ _ hs.le]
            norm_num
          simpa only [he] using hb
        calc
          _=(μ F)⁻¹*μ (F∩Metric.ball x r) := ProbabilityTheory.cond_apply hF μ _
          _≤(μ F)⁻¹*((2 : ENNReal)^s*(ENNReal.ofReal r)^s) := by gcongr <;> assumption
          _=A*(ENNReal.ofReal r)^s := by dsimp only [A];rw [mul_assoc]
          _≤(A+B)*(ENNReal.ofReal r)^s := by gcongr <;> assumption
      · rw [ProbabilityTheory.cond_apply hF μ _,Set.not_nonempty_iff_eq_empty.mp hS,
          measure_empty,mul_zero]
        exact bot_le
    · have hpow : D≤(ENNReal.ofReal r)^s :=
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (le_of_not_gt hrsmall)) hs.le
      have hm : ProbabilityTheory.cond μ F (Metric.ball x r)≤1 := by
        simpa only [measure_univ] using measure_mono (μ := ProbabilityTheory.cond μ F)
          (subset_univ (Metric.ball x r))
      calc
        _≤1 := hm
        _=B*D := (ENNReal.inv_mul_cancel hDpos.ne' hDtop).symm
        _≤B*(ENNReal.ofReal r)^s := by gcongr <;> assumption
        _≤(A+B)*(ENNReal.ofReal r)^s := by gcongr <;> assumption
  calc
    _≤(A+B)*(ENNReal.ofReal r)^s := hlocal
    _≤ENNReal.ofReal C*(ENNReal.ofReal r)^s := by gcongr <;> assumption
    _=ENNReal.ofReal (C*r^s) := by
      rw [ENNReal.ofReal_mul hC.le,←ENNReal.ofReal_rpow_of_pos hr]

end HarmonicMeasure.Approximation
