module

public import HarmonicMeasure.DyadicRegularCount
public import HarmonicMeasure.DyadicInformationTail
public import HarmonicMeasure.DyadicJumpIntervals
public import HarmonicMeasure.TailMinimumGain

@[expose] public section


/-! The actual high-probability regular-level count in the manuscript. The
information tails, jump probability and uniform tail-minimum gain are all
proved from actual ball growth and bounded carrying; none is a premise here. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Approximation

 theorem measure_few_dyadicRegular_tendsto_zero (d : ℕ) (hd : 0<d)
    (μ : Measure (GridSpace d)) [IsFiniteMeasure μ]
    (C s : ℝ) (hC : 0<C)
    (hg : ∀ x r,0<r → μ (Metric.closedBall x r)≤ENNReal.ofReal (C*r^s))
    (hcarried : ∀ᵐ x ∂μ,‖x‖≤1) (t : ℝ) (ht : 0<t) (hst : t<s)
    (C0 : ℕ) (hC0 : (s-t)*(C0 : ℝ)>(d : ℝ)+2) :
    Tendsto (fun n : ℕ => μ {x | (dyadicRegularCount d μ t n (C0*n) x : ℝ)≤
      (n : ℝ)/(3*Real.log (n : ℝ)/Real.log 2)}) atTop (𝓝 0) := by
  let B : ℝ := Real.log (C*(Real.sqrt d)^s)/Real.log 2
  have hgain := eventually_uniform_tailMinimum_gain (s-t) ((d : ℝ)+1-t) B
    (sub_pos.mpr hst) C0 (by linarith)
  have hC0pos : 0<C0 := by
    by_contra h
    have hz : C0=0 := Nat.eq_zero_of_not_pos h
    rw [hz,Nat.cast_zero,mul_zero] at hC0
    linarith [(Nat.cast_nonneg d : (0 : ℝ)≤d)]
  have hbound : ∀ᶠ n : ℕ in atTop,
      μ {x | (dyadicRegularCount d μ t n (C0*n) x : ℝ)≤
        (n : ℝ)/(3*Real.log (n : ℝ)/Real.log 2)}≤
      μ {x | (((d+1)*n : ℕ) : ℝ)<dyadicInformation d n μ x}+
        μ (dyadicLargeJumpEvent d μ n (C0*n)) := by
    filter_upwards [hgain,eventually_ge_atTop 2] with n hnGain hn2
    have hsub : ∀ᵐ x ∂μ,
        x∈{x | (dyadicRegularCount d μ t n (C0*n) x : ℝ)≤
          (n : ℝ)/(3*Real.log (n : ℝ)/Real.log 2)} →
        x∈{x | (((d+1)*n : ℕ) : ℝ)<dyadicInformation d n μ x}∪
          dyadicLargeJumpEvent d μ n (C0*n) := by
      filter_upwards [ae_dyadicInformation_lower d hd μ C s hC hg,
        ae_dyadicDrift_tendsto d hd μ C s hC hg t hst] with x hx hb hcount
      by_contra hnot
      have hU : dyadicInformation d n μ x≤(((d+1)*n : ℕ) : ℝ) :=
        le_of_not_gt (fun h => hnot (Or.inl h))
      have hJ : x∉dyadicLargeJumpEvent d μ n (C0*n) := fun h => hnot (Or.inr h)
      have hlower : ∀ k : ℕ,(s-t)*(k : ℝ)-B≤dyadicDrift d μ t x k := by
        intro k
        have hl := hx k
        change s*(k : ℝ)-B≤dyadicInformation d k μ x at hl
        unfold dyadicDrift
        linarith
      have hupper : dyadicDrift d μ t x n≤((d : ℝ)+1-t)*(n : ℝ) := by
        unfold dyadicDrift
        push_cast at hU
        nlinarith only [hU]
      have hG := hnGain (dyadicDrift d μ t x) hb hlower hupper
      have hinc (j : ℕ) (hj : j∈Finset.Ico n (C0*n)) :
          dyadicDrift d μ t x (j+1)-dyadicDrift d μ t x j≤
            3*Real.log (n : ℝ)/Real.log 2 := by
        have hbad : ¬3*Real.log (n : ℝ)/Real.log 2<
            dyadicInformation d (j+1) μ x-dyadicInformation d j μ x := by
          intro h
          apply hJ
          exact Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hj,h⟩⟩
        have hi := le_of_not_gt hbad
        unfold dyadicDrift
        push_cast
        linarith
      have hnReal : (1 : ℝ)<n := by exact_mod_cast (lt_of_lt_of_le (by decide : 1<2) hn2)
      have hBpos : 0<3*Real.log (n : ℝ)/Real.log 2 :=
        div_pos (mul_pos (by norm_num) (Real.log_pos hnReal)) (Real.log_pos (by norm_num))
      have hnM : n≤C0*n := by simpa using Nat.mul_le_mul_right n (show 1≤C0 from hC0pos)
      have hmany := lt_regular_count_of_tailMinimum_gain (dyadicDrift d μ t x) hb
        n (C0*n) hnM (n : ℝ) (3*Real.log (n : ℝ)/Real.log 2) hBpos hinc hG
      rw [←dyadicRegularCount_eq_tail_count d μ t n (C0*n) x hb] at hmany
      exact not_lt_of_ge hcount hmany
    exact (measure_mono_ae hsub).trans (measure_union_le _ _)
  have hlim : Tendsto (fun n : ℕ =>
      μ {x | (((d+1)*n : ℕ) : ℝ)<dyadicInformation d n μ x}+
        μ (dyadicLargeJumpEvent d μ n (C0*n))) atTop (𝓝 0) := by
    simpa only [add_zero] using
      (measure_dyadicInformation_gt_dimension_tendsto_zero d μ hcarried).add
        (measure_dyadicLargeJumpEvent_tendsto_zero d C0 μ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall (fun _ => bot_le)) hbound

end HarmonicMeasure.Approximation
