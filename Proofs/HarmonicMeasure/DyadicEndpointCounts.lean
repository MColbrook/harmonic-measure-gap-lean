module

public import HarmonicMeasure.DyadicUsefulLevels
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section


/-! Deleting a fixed number of initial levels preserves the actual
probability-one asymptotic useful-level count, with an explicit factor two. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
variable {X : Type*}

 theorem eventCount_Ico_add_le (A : ℕ → Set X) (x : X) (n M l : ℕ) :
    eventCount (Finset.Ico n M) A x≤l+eventCount (Finset.Ico (n+l) M) A x := by
  have hs : (Finset.Ico n M).filter (fun j => x∈A j)⊆
      (Finset.Ico n (n+l))∪((Finset.Ico (n+l) M).filter (fun j => x∈A j)) := by
    intro j hj
    obtain ⟨hjI,hjA⟩ := Finset.mem_filter.mp hj
    obtain ⟨hjn,hjM⟩ := Finset.mem_Ico.mp hjI
    by_cases hjl : j<n+l
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_Ico.mpr ⟨hjn,hjl⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨le_of_not_gt hjl,hjM⟩,hjA⟩))
  unfold eventCount
  calc
    _≤_ := Finset.card_le_card hs
    _≤_ := Finset.card_union_le _ _
    _=l+_ := by simp

 theorem eventually_fixed_le_dyadic_count_threshold (l : ℕ) :
    ∀ᶠ n : ℕ in atTop,(l : ℝ)≤(n : ℝ)/(12*(Real.log (n : ℝ)/Real.log 2)) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)/(n : ℝ)) atTop (𝓝 0) := by
    simpa only [one_mul,add_zero,pow_one,Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ =>
      12*(l : ℝ)*(Real.log (n : ℝ)/Real.log 2)/(n : ℝ)) atTop (𝓝 0) := by
    convert hlog.const_mul (12*(l : ℝ)/Real.log 2) using 1
    · ext n;ring
    · ring
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ)<1)),
    eventually_ge_atTop 2] with n hn hn2
  have hnr : (1 : ℝ)<n := by exact_mod_cast (lt_of_lt_of_le (by decide : 1<2) hn2)
  have hnp : (0 : ℝ)<n := zero_lt_one.trans hnr
  have hLp : 0<Real.log (n : ℝ)/Real.log 2 := div_pos (Real.log_pos hnr) (Real.log_pos (by norm_num))
  apply (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ)<12) hLp)).mpr
  have hb := (div_lt_one hnp).mp hn
  nlinarith only [hb]

 theorem measure_few_cut_dyadicUseful_tendsto_zero_of_open_growth
    (d : ℕ) (hd : 0<d) (μ : Measure (GridSpace d)) [IsFiniteMeasure μ]
    (C s : ℝ) (hC : 0<C)
    (hg : ∀ x r,0<r → μ (Metric.ball x r)≤ENNReal.ofReal (C*r^s))
    (hcarried : ∀ᵐ x ∂μ,‖x‖≤1) (t : ℝ) (ht : 0<t) (hst : t<s)
    (C0 : ℕ) (hC0 : (s-t)*(C0 : ℝ)>(d : ℝ)+2) (l : ℕ) :
    Tendsto (fun n : ℕ => μ {x | (dyadicUsefulCount d μ t (n+l) (C0*n)
      (ENNReal.ofReal (((Real.log (n : ℝ)/Real.log 2)^2)⁻¹)) x : ℝ)≤
        (n : ℝ)/(12*(Real.log (n : ℝ)/Real.log 2))}) atTop (𝓝 0) := by
  have hlim := measure_few_dyadicUseful_tendsto_zero_of_open_growth
    d hd μ C s hC hg hcarried t ht hst C0 hC0
  have hb : ∀ᶠ n : ℕ in atTop,
      μ {x | (dyadicUsefulCount d μ t (n+l) (C0*n)
        (ENNReal.ofReal (((Real.log (n : ℝ)/Real.log 2)^2)⁻¹)) x : ℝ)≤
          (n : ℝ)/(12*(Real.log (n : ℝ)/Real.log 2))}≤
      μ {x | (dyadicUsefulCount d μ t n (C0*n)
        (ENNReal.ofReal (((Real.log (n : ℝ)/Real.log 2)^2)⁻¹)) x : ℝ)≤
          (n : ℝ)/(6*(Real.log (n : ℝ)/Real.log 2))} := by
    filter_upwards [eventually_fixed_le_dyadic_count_threshold l] with n hn
    apply measure_mono
    intro x hx
    change (dyadicUsefulCount d μ t (n+l) (C0*n)
      (ENNReal.ofReal (((Real.log (n : ℝ)/Real.log 2)^2)⁻¹)) x : ℝ)≤
        (n : ℝ)/(12*(Real.log (n : ℝ)/Real.log 2)) at hx
    change (dyadicUsefulCount d μ t n (C0*n)
      (ENNReal.ofReal (((Real.log (n : ℝ)/Real.log 2)^2)⁻¹)) x : ℝ)≤
        (n : ℝ)/(6*(Real.log (n : ℝ)/Real.log 2))
    have hcount := eventCount_Ico_add_le
      (fun j => dyadicUsefulRegular d μ t j (ENNReal.ofReal (((Real.log (n : ℝ)/Real.log 2)^2)⁻¹))) x n (C0*n) l
    have hreal : (dyadicUsefulCount d μ t n (C0*n)
        (ENNReal.ofReal (((Real.log (n : ℝ)/Real.log 2)^2)⁻¹)) x : ℝ)≤(l : ℝ)+
        (dyadicUsefulCount d μ t (n+l) (C0*n)
        (ENNReal.ofReal (((Real.log (n : ℝ)/Real.log 2)^2)⁻¹)) x : ℝ) := by exact_mod_cast hcount
    have heq : (n : ℝ)/(6*(Real.log (n : ℝ)/Real.log 2))=
        2*((n : ℝ)/(12*(Real.log (n : ℝ)/Real.log 2))) := by field_simp <;>ring
    linarith only [hreal,hn,hx,heq]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall (fun _ => bot_le)) hb

end HarmonicMeasure.Approximation
