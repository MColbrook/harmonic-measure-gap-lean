module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import HarmonicMeasure.DyadicBallCover
public import HarmonicMeasure.DyadicRadii
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section


/-! Actual dyadic cube growth gives uniform actual ball growth with an explicit
5^d*2^t coefficient. The radius and finite covering are constructed for each
ball, while the coefficient is chosen before all centres and radii. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Approximation

 theorem dyadicRadius_ratio_rpow (j k : ℕ) (hjk : j≤k) (t : ℝ) :
    (dyadicRadius k/dyadicRadius j)^t=(2 : ℝ)^(-t*(((k-j : ℕ) : ℝ))) := by
  have hR (n : ℕ) : dyadicRadius n=(2 : ℝ)^(-(n : ℝ)) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ)≤2),Real.rpow_natCast]
    simp only [dyadicRadius,one_div,inv_pow]
  rw [hR k,hR j,←Real.rpow_sub (by norm_num : (0 : ℝ)<2)]
  have he : -(k : ℝ)-(-(j : ℝ))= -(((k-j : ℕ) : ℝ)) := by rw [Nat.cast_sub hjk];ring
  rw [he,←Real.rpow_mul (by norm_num : (0 : ℝ)≤2)]
  congr 1
  ring

 theorem closedBall_growth_of_dyadic (d : ℕ) (ν : Measure (GridSpace d)) [IsProbabilityMeasure ν]
    (j : ℕ) (t : ℝ) (ht : 0<t) (K : ℝ≥0∞) (hK : 1≤K) (hKfin : K≠∞)
    (hgrid : ∀ k,j≤k → ∀ a : Fin d → ℤ,ν (dyadicCube d k a)≤
      K*ENNReal.ofReal ((2 : ℝ)^(-t*(((k-j : ℕ) : ℝ))))) :
    ∀ x r,0<r → ν (Metric.closedBall x r)≤
      ENNReal.ofReal (((5 : ℝ)^d*(2 : ℝ)^t*K.toReal)*(r/dyadicRadius j)^t) := by
  have hKR : 1≤K.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hKfin hK
  have hRj : 0<dyadicRadius j := dyadicRadius_pos j
  have h5 : 1≤(5 : ℝ)^d := one_le_pow₀ (by norm_num)
  have h2 : 1≤(2 : ℝ)^t := Real.one_le_rpow (by norm_num) ht.le
  have hM : 1≤(5 : ℝ)^d*(2 : ℝ)^t*K.toReal := by
    calc
      1≤(5 : ℝ)^d := h5
      _≤(5 : ℝ)^d*(2 : ℝ)^t := le_mul_of_one_le_right (by positivity) h2
      _≤_ := le_mul_of_one_le_right (by positivity) hKR
  intro x r hr
  by_cases hrj : r≤dyadicRadius j
  · obtain ⟨k,hjk,hkr,hclose,hmesh⟩ := exists_comparable_dyadic_level j r hr hrj
    have hb := measure_closedBall_le_of_dyadic_bound d k ν x r hmesh
      (K*ENNReal.ofReal ((2 : ℝ)^(-t*(((k-j : ℕ) : ℝ))))) (hgrid k hjk)
    rw [←dyadicRadius_ratio_rpow j k hjk t] at hb
    have hrad : dyadicRadius k/dyadicRadius j≤(2*r)/dyadicRadius j :=
      div_le_div_of_nonneg_right hclose.le hRj.le
    have hpow : (dyadicRadius k/dyadicRadius j)^t≤((2*r)/dyadicRadius j)^t :=
      Real.rpow_le_rpow (div_nonneg (dyadicRadius_pos k).le hRj.le) hrad ht.le
    calc
      _≤(5 : ℝ≥0∞)^d*(K*ENNReal.ofReal ((dyadicRadius k/dyadicRadius j)^t)) := hb
      _≤(5 : ℝ≥0∞)^d*(K*ENNReal.ofReal (((2*r)/dyadicRadius j)^t)) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hpow))
      _ = _ := by
        have hfive : (5 : ℝ≥0∞)^d=ENNReal.ofReal ((5 : ℝ)^d) := by
          simpa only [ENNReal.ofReal_ofNat] using
            (ENNReal.ofReal_pow (by norm_num : (0 : ℝ)≤5) d).symm
        rw [hfive,←ENNReal.ofReal_toReal hKfin,
          ←ENNReal.ofReal_mul ENNReal.toReal_nonneg,←ENNReal.ofReal_mul (by positivity)]
        simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
        congr 1
        rw [show (2*r)/dyadicRadius j=2*(r/dyadicRadius j) by ring,
          Real.mul_rpow (by norm_num : (0 : ℝ)≤2) (div_nonneg hr.le hRj.le)]
        ring
  · have hrr : 1≤r/dyadicRadius j := (le_div_iff₀ hRj).mpr (by
      simpa only [one_mul] using (le_of_lt (lt_of_not_ge hrj)))
    have hp : 1≤(r/dyadicRadius j)^t := Real.one_le_rpow hrr ht.le
    have hb : 1≤((5 : ℝ)^d*(2 : ℝ)^t*K.toReal)*(r/dyadicRadius j)^t :=
      hM.trans (le_mul_of_one_le_right (zero_le_one.trans hM) hp)
    calc
      ν (Metric.closedBall x r)≤ν univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
      _ ≤ _ := by
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hb

end HarmonicMeasure.Approximation
