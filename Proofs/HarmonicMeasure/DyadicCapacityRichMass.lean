module

public import HarmonicMeasure.DyadicCapacityRich

@[expose] public section


/-! Explicit probability-mass-one form of the genuine capacity-rich conclusion.
No capacity-sum measurability is required: the actual good sets are Borel. -/
noncomputable section
open Filter Set Function MeasureTheory
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
variable {X : Type*} [MeasurableSpace X]

 theorem probability_good_mass_tendsto_one (μ : Measure X) [IsProbabilityMeasure μ]
    (F : Set X) (hFfull : μ Fᶜ=0) (G : ℕ → Set X)
    (hG : ∀ n,MeasurableSet (G n))
    (hmiss : Tendsto (fun n => μ (F\G n)) atTop (𝓝 0)) :
    Tendsto (fun n => μ (G n)) atTop (𝓝 1) := by
  have hid (n : ℕ) : 1-μ (G n)=μ (F\G n) := by
    have hi : μ (F\G n)=μ (G n)ᶜ := by
      change μ (F∩(G n)ᶜ)=μ (G n)ᶜ
      rw [inter_comm]
      exact measure_inter_conull hFfull
    rw [hi,measure_compl (hG n) (measure_ne_top μ _),measure_univ]
  apply (ENNReal.tendsto_const_sub_nhds_zero_iff (by simp : (1 : ℝ≥0∞)≠∞)
    (fun n => by simpa only [measure_univ] using measure_mono (μ := μ) (subset_univ (G n)))).mp
  simpa only [hid] using hmiss

 theorem exists_borel_capacity_rich_sets_mass_one (d : ℕ) (hd : 3≤d)
    (μ : Measure (GridSpace d)) [IsProbabilityMeasure μ]
    (E F : Set (GridSpace d)) (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hFE : F⊆E) (hFfull : μ Fᶜ=0)
    (C s : ℝ) (hC : 0<C)
    (hg : ∀ x r,0<r → μ (Metric.ball x r)≤ENNReal.ofReal (C*r^s))
    (hcarried : ∀ᵐ x ∂μ,‖x‖≤1) (t : ℝ) (hqt : ((d-2 : ℕ) : ℝ)<t) (hst : t<s)
    (C0 : ℕ) (hC0 : (s-t)*(C0 : ℝ)>(d : ℝ)+2) :
    ∃ c : ℝ,0<c ∧ ∃ G : ℕ → Set (GridSpace d),
      (∀ n,MeasurableSet (G n) ∧ G n⊆F) ∧
      Tendsto (fun n => μ (G n)) atTop (𝓝 1) ∧
      ∀ n : ℕ,2≤n → ∀ x∈G n,
        ENNReal.ofReal (c*(n : ℝ)/(Real.log (n : ℝ)/Real.log 2)^3)≤
          ∑ j∈Finset.Icc n (C0*n),(2 : ℝ≥0∞)^((d-2)*j)*
            newtonianCapacityOn d (E∩Metric.closedBall x (dyadicRadius j)) := by
  obtain ⟨c,hc,G,hG,hmiss,hcap⟩ := exists_borel_capacity_rich_sets d hd μ E F hE hF hFE hFfull
    C s hC hg hcarried t hqt hst C0 hC0
  exact ⟨c,hc,G,hG,probability_good_mass_tendsto_one μ F hFfull G (fun n => (hG n).1) hmiss,hcap⟩

end HarmonicMeasure.Approximation
