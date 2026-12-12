module

public import HarmonicMeasure.DyadicManyRegularOpen
public import HarmonicMeasure.DyadicConditionalTrimming

@[expose] public section


/-! Actual regular levels retained after the manuscript's conditional-mass
trimming. There are >n/(6*log_2 n) such levels with probability tending to one;
the conditional ratios, counts and exceptional probabilities are all actual. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation

def dyadicUsefulRegular (d : ℕ) (μ : Measure (GridSpace d)) (t : ℝ) (j : ℕ)
    (β : ℝ≥0∞) : Set (GridSpace d) :=
  dyadicRegular d μ t j∩{x | β≤dyadicRegularProbability d μ t j x}

def dyadicUsefulCount (d : ℕ) (μ : Measure (GridSpace d)) (t : ℝ) (n M : ℕ)
    (β : ℝ≥0∞) (x : GridSpace d) : ℕ :=
  eventCount (Finset.Ico n M) (fun j => dyadicUsefulRegular d μ t j β) x

 theorem measurableSet_dyadicUsefulRegular (d : ℕ) (μ : Measure (GridSpace d))
    (t : ℝ) (j : ℕ) (β : ℝ≥0∞) : MeasurableSet (dyadicUsefulRegular d μ t j β) :=
  (measurableSet_dyadicRegular d μ t j).inter
    (measurableSet_le measurable_const (measurable_dyadicRegularProbability d μ t j))

 theorem measurable_dyadicUsefulCount (d : ℕ) (μ : Measure (GridSpace d))
    (t : ℝ) (n M : ℕ) (β : ℝ≥0∞) : Measurable (dyadicUsefulCount d μ t n M β) :=
  measurable_eventCount _ _ (fun j _ => measurableSet_dyadicUsefulRegular d μ t j β)

 theorem smallConditional_add_useful_eq_regular (d : ℕ) (μ : Measure (GridSpace d))
    (t : ℝ) (n M : ℕ) (β : ℝ≥0∞) (x : GridSpace d) :
    dyadicSmallConditionalCount d μ t n M β x+dyadicUsefulCount d μ t n M β x=
      dyadicRegularCount d μ t n M x := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.Ico n M).filter (fun j => x∈dyadicRegular d μ t j))
    (fun j => dyadicRegularProbability d μ t j x<β)
  simpa only [dyadicSmallConditionalCount,dyadicUsefulCount,eventCount,dyadicRegularCount,
    Finset.filter_filter,mem_dyadicConditionalBad_iff,not_lt,dyadicUsefulRegular,Set.mem_inter_iff,
    mem_ofPred_eq] using h

 theorem measure_few_dyadicUseful_tendsto_zero (d : ℕ) (hd : 0<d)
    (μ : Measure (GridSpace d)) [IsFiniteMeasure μ]
    (C s : ℝ) (hC : 0<C)
    (hg : ∀ x r,0<r → μ (Metric.closedBall x r)≤ENNReal.ofReal (C*r^s))
    (hcarried : ∀ᵐ x ∂μ,‖x‖≤1) (t : ℝ) (ht : 0<t) (hst : t<s)
    (C0 : ℕ) (hC0 : (s-t)*(C0 : ℝ)>(d : ℝ)+2) :
    Tendsto (fun n : ℕ => μ {x | (dyadicUsefulCount d μ t n (C0*n)
      (ENNReal.ofReal (((Real.log (n : ℝ)/Real.log 2)^2)⁻¹)) x : ℝ)≤
        (n : ℝ)/(6*(Real.log (n : ℝ)/Real.log 2))}) atTop (𝓝 0) := by
  have hbound : ∀ᶠ n : ℕ in atTop,
      μ {x | (dyadicUsefulCount d μ t n (C0*n)
        (ENNReal.ofReal (((Real.log (n : ℝ)/Real.log 2)^2)⁻¹)) x : ℝ)≤
          (n : ℝ)/(6*(Real.log (n : ℝ)/Real.log 2))}≤
      μ {x | (dyadicRegularCount d μ t n (C0*n) x : ℝ)≤
        (n : ℝ)/(3*Real.log (n : ℝ)/Real.log 2)}+
      μ {x | (n : ℝ)/(6*(Real.log (n : ℝ)/Real.log 2))<
        (dyadicSmallConditionalCount d μ t n (C0*n)
          (ENNReal.ofReal (((Real.log (n : ℝ)/Real.log 2)^2)⁻¹)) x : ℝ)} := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hnr : (1 : ℝ)<n := by exact_mod_cast (lt_of_lt_of_le (by decide : 1<2) hn)
    have heq : 2*((n : ℝ)/(6*(Real.log (n : ℝ)/Real.log 2)))=
        (n : ℝ)/(3*Real.log (n : ℝ)/Real.log 2) := by
      field_simp
      <;>ring
    apply le_trans (measure_mono (fun x hx => ?_)) (measure_union_le _ _)
    by_cases hbad : (n : ℝ)/(6*(Real.log (n : ℝ)/Real.log 2))<
        (dyadicSmallConditionalCount d μ t n (C0*n)
          (ENNReal.ofReal (((Real.log (n : ℝ)/Real.log 2)^2)⁻¹)) x : ℝ)
    · exact Or.inr hbad
    · apply Or.inl
      have hb := le_of_not_gt hbad
      have hid : (dyadicSmallConditionalCount d μ t n (C0*n)
          (ENNReal.ofReal (((Real.log (n : ℝ)/Real.log 2)^2)⁻¹)) x : ℝ)+
          (dyadicUsefulCount d μ t n (C0*n)
          (ENNReal.ofReal (((Real.log (n : ℝ)/Real.log 2)^2)⁻¹)) x : ℝ)=
          (dyadicRegularCount d μ t n (C0*n) x : ℝ) := by
        exact_mod_cast smallConditional_add_useful_eq_regular d μ t n (C0*n) _ x
      change (dyadicRegularCount d μ t n (C0*n) x : ℝ)≤
        (n : ℝ)/(3*Real.log (n : ℝ)/Real.log 2)
      change (dyadicUsefulCount d μ t n (C0*n)
        (ENNReal.ofReal (((Real.log (n : ℝ)/Real.log 2)^2)⁻¹)) x : ℝ)≤
          (n : ℝ)/(6*(Real.log (n : ℝ)/Real.log 2)) at hx
      rw [←heq]
      linarith only [hx,hb,hid]
  have hlim : Tendsto (fun n : ℕ =>
      μ {x | (dyadicRegularCount d μ t n (C0*n) x : ℝ)≤
        (n : ℝ)/(3*Real.log (n : ℝ)/Real.log 2)}+
      μ {x | (n : ℝ)/(6*(Real.log (n : ℝ)/Real.log 2))<
        (dyadicSmallConditionalCount d μ t n (C0*n)
          (ENNReal.ofReal (((Real.log (n : ℝ)/Real.log 2)^2)⁻¹)) x : ℝ)}) atTop (𝓝 0) := by
    simpa only [add_zero] using
      (measure_few_dyadicRegular_tendsto_zero d hd μ C s hC hg hcarried t ht hst C0 hC0).add
        (measure_large_smallConditionalCount_tendsto_zero d C0 μ t)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall (fun _ => bot_le)) hbound

 theorem measure_few_dyadicUseful_tendsto_zero_of_open_growth (d : ℕ) (hd : 0<d)
    (μ : Measure (GridSpace d)) [IsFiniteMeasure μ]
    (C s : ℝ) (hC : 0<C)
    (hg : ∀ x r,0<r → μ (Metric.ball x r)≤ENNReal.ofReal (C*r^s))
    (hcarried : ∀ᵐ x ∂μ,‖x‖≤1) (t : ℝ) (ht : 0<t) (hst : t<s)
    (C0 : ℕ) (hC0 : (s-t)*(C0 : ℝ)>(d : ℝ)+2) :
    Tendsto (fun n : ℕ => μ {x | (dyadicUsefulCount d μ t n (C0*n)
      (ENNReal.ofReal (((Real.log (n : ℝ)/Real.log 2)^2)⁻¹)) x : ℝ)≤
        (n : ℝ)/(6*(Real.log (n : ℝ)/Real.log 2))}) atTop (𝓝 0) := by
  exact measure_few_dyadicUseful_tendsto_zero d hd μ (C*(2 : ℝ)^s) s
    (mul_pos hC (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ)<2) s))
    (HarmonicMeasure.Potential.closedBall_growth_of_openBall_growth μ C s hg)
    hcarried t ht hst C0 hC0

end HarmonicMeasure.Approximation
