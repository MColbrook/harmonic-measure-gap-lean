module

public import HarmonicMeasure.EnergyFromGrowth

@[expose] public section


/-! The quantitative R^-q energy scale of an actual probability with a
normalized ball-growth bound. The intermediate growth exponent s is real;
only the actual Riesz-kernel exponent q is natural. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Potential
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

 theorem rieszEnergy_ne_top_of_ball_growth (μ : Measure X) [IsFiniteMeasure μ]
    (q : ℕ) (hq : 0<q) (C : ℝ≥0∞) (hC : C≠∞) (s : ℝ) (hs : (q : ℝ)<s)
    (hg : ∀ x r,0<r → μ (Metric.closedBall x r)≤C*(ENNReal.ofReal r)^s) :
    rieszEnergy q μ≠∞ := by
  have hb := rieszEnergy_le_of_ball_growth μ q hq C hC s hs hg 1 zero_lt_one
  exact ne_top_of_le_ne_top (by finiteness) hb

 theorem rieszEnergy_le_of_scaled_ball_growth (μ : Measure X) [IsProbabilityMeasure μ]
    (q : ℕ) (hq : 0<q) (s : ℝ) (hs : (q : ℝ)<s) (K R : ℝ) (hK : 0≤K) (hR : 0<R)
    (hg : ∀ x r,0<r → μ (Metric.closedBall x r)≤ENNReal.ofReal (K*(r/R)^s)) :
    rieszEnergy q μ≤ENNReal.ofReal ((1+K*(q : ℝ)/(s-(q : ℝ)))/R^q) := by
  have hqr : (0 : ℝ)<q := by exact_mod_cast hq
  have hs0 : 0<s := hqr.trans hs
  have hp : -s/(q : ℝ)+1<0 := by
    have ht : -s/(q : ℝ) < -1 := (div_lt_iff₀ hqr).mpr (by linarith)
    linarith
  have hC0 : 0≤K/R^s := div_nonneg hK (Real.rpow_nonneg hR.le _)
  have hgrowth : ∀ x r,0<r → μ (Metric.closedBall x r)≤
      ENNReal.ofReal (K/R^s)*(ENNReal.ofReal r)^s := by
    intro x r hr
    calc
      _ ≤ ENNReal.ofReal (K*(r/R)^s) := hg x r hr
      _ = _ := by
        rw [ENNReal.ofReal_rpow_of_nonneg hr.le hs0.le,←ENNReal.ofReal_mul hC0,
          Real.div_rpow hr.le hR.le]
        congr 1
        ring
  let A : ℝ := (R^q)⁻¹
  have hA : 0<A := inv_pos.mpr (pow_pos hR q)
  have hB : 0≤ -A^(-s/(q : ℝ)+1)/(-s/(q : ℝ)+1) :=
    div_nonneg_of_nonpos (neg_nonpos.mpr (Real.rpow_nonneg hA.le _)) hp.le
  have hAr : A=R^(-(q : ℝ)) := by
    rw [Real.rpow_neg hR.le,Real.rpow_natCast]
  have hpower : A^(-s/(q : ℝ)+1)=R^s/R^q := by
    calc
      _ = (R^(-(q : ℝ)))^(-s/(q : ℝ)+1) := by rw [hAr]
      _ = R^((-(q : ℝ))*(-s/(q : ℝ)+1)) :=
        (Real.rpow_mul hR.le _ _).symm
      _ = R^(s-(q : ℝ)) := by
        congr 1
        field_simp
        <;>ring
      _ = R^s/R^q := by rw [Real.rpow_sub hR,Real.rpow_natCast]
  have hb := rieszEnergy_le_of_ball_growth μ q hq (ENNReal.ofReal (K/R^s))
    ENNReal.ofReal_ne_top s hs hgrowth A hA
  simp only [measure_univ,one_pow,one_mul] at hb
  calc
    _ ≤ ENNReal.ofReal A+ENNReal.ofReal (K/R^s)*
        ENNReal.ofReal (-A^(-s/(q : ℝ)+1)/(-s/(q : ℝ)+1)) := hb
    _ = _ := by
      rw [←ENNReal.ofReal_mul hC0,←ENNReal.ofReal_add hA.le (mul_nonneg hC0 hB)]
      congr 1
      rw [hpower]
      dsimp [A]
      field_simp [hqr.ne',hp.ne,(pow_pos hR q).ne',(Real.rpow_pos_of_pos hR s).ne',
        (sub_pos.mpr hs).ne',(sub_neg.mpr hs).ne]
      have hcancel := congrArg (fun z : ℝ => K*(q : ℝ)*z)
        (mul_inv_cancel₀ ((sub_neg.mpr hs).ne))
      simp only [sub_eq_add_neg,div_eq_mul_inv,add_comm (-s) (q : ℝ)] at hcancel ⊢
      nlinarith only [hcancel]


end HarmonicMeasure.Potential
