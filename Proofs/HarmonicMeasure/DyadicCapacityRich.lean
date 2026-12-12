module

public import HarmonicMeasure.DyadicShiftedSum
public import HarmonicMeasure.DyadicEndpointCounts

@[expose] public section


/-! The manuscript's genuine capacity-rich-scale conclusion. The Borel good
sets are explicitly obtained from actual useful-level counts, so the proof
needs no assumed measurability of capacity as a function of centre. This file
does not assert that separate semicontinuity statement. -/
noncomputable section
open Filter Set Function MeasureTheory
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation

 theorem exists_borel_capacity_rich_sets (d : ℕ) (hd : 3≤d)
    (μ : Measure (GridSpace d)) [IsProbabilityMeasure μ]
    (E F : Set (GridSpace d)) (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hFE : F⊆E) (hFfull : μ Fᶜ=0)
    (C s : ℝ) (hC : 0<C)
    (hg : ∀ x r,0<r → μ (Metric.ball x r)≤ENNReal.ofReal (C*r^s))
    (hcarried : ∀ᵐ x ∂μ,‖x‖≤1) (t : ℝ) (hqt : ((d-2 : ℕ) : ℝ)<t) (hst : t<s)
    (C0 : ℕ) (hC0 : (s-t)*(C0 : ℝ)>(d : ℝ)+2) :
    ∃ c : ℝ,0<c ∧ ∃ G : ℕ → Set (GridSpace d),
      (∀ n,MeasurableSet (G n) ∧ G n⊆F) ∧
      Tendsto (fun n => μ (F\G n)) atTop (𝓝 0) ∧
      ∀ n : ℕ,2≤n → ∀ x∈G n,
        ENNReal.ofReal (c*(n : ℝ)/(Real.log (n : ℝ)/Real.log 2)^3)≤
          ∑ j∈Finset.Icc n (C0*n),(2 : ℝ≥0∞)^((d-2)*j)*
            newtonianCapacityOn d (E∩Metric.closedBall x (dyadicRadius j)) := by
  obtain ⟨l,hl⟩ := exists_dyadic_diameter_shift d
  let c : ℝ := regularCapacityConstant d t*(dyadicRadius l)^(d-2)/12
  have hc : 0<c := by
    dsimp only [c]
    exact div_pos (mul_pos (regularCapacityConstant_pos d hd t hqt)
      (pow_pos (dyadicRadius_pos l) _)) (by norm_num)
  let G : ℕ → Set (GridSpace d) := fun n => F∩
    {x | (n : ℝ)/(12*(Real.log (n : ℝ)/Real.log 2))<
      (dyadicUsefulCount d μ t (n+l) (C0*n)
        (ENNReal.ofReal (((Real.log (n : ℝ)/Real.log 2)^2)⁻¹)) x : ℝ)}
  have hG : ∀ n,MeasurableSet (G n) ∧ G n⊆F := by
    intro n
    refine ⟨hF.inter (measurableSet_lt measurable_const ?_),inter_subset_left⟩
    exact (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
      (measurable_dyadicUsefulCount d μ t (n+l) (C0*n) _)
  have htpos : 0<t := (Nat.cast_nonneg (d-2)).trans_lt hqt
  have hlim := measure_few_cut_dyadicUseful_tendsto_zero_of_open_growth
    d (by omega) μ C s hC hg hcarried t htpos hst C0 hC0 l
  have hmiss : Tendsto (fun n => μ (F\G n)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall (fun _ => bot_le))
    apply Eventually.of_forall
    intro n
    apply measure_mono
    intro x hx
    change (dyadicUsefulCount d μ t (n+l) (C0*n)
      (ENNReal.ofReal (((Real.log (n : ℝ)/Real.log 2)^2)⁻¹)) x : ℝ)≤
        (n : ℝ)/(12*(Real.log (n : ℝ)/Real.log 2))
    exact le_of_not_gt (fun h => hx.2 ⟨hx.1,h⟩)
  have hEfull : μ Eᶜ=0 := measure_mono_null (compl_subset_compl.mpr hFE) hFfull
  refine ⟨c,hc,G,hG,hmiss,?_⟩
  intro n hn x hx
  simpa only [normalizedCapacityTerm,one_mul] using
    dyadic_capacity_sum_of_useful_count d hd μ E hE hEfull t hqt n (C0*n) l hn hl x hx.2

end HarmonicMeasure.Approximation
