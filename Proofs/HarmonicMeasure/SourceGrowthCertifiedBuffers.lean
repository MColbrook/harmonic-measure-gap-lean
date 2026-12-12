module

public import HarmonicMeasure.SourceCertifiedBuffers
public import HarmonicMeasure.RestrictedRealGrowth

@[expose] public section


/-! Strengthened retained source data: the manuscript unit-coefficient local
growth AND an actual original restricted real ball-growth constant are kept
with F. F, its positive mass, both growth constants, the rich coefficient and
Borel sets are all chosen before every bandwidth eta. -/
noncomputable section
open Filter Set Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace HarmonicMeasure.Approximation

theorem exists_original_measure_growth_certified_buffers (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (GridSpace d)) [IsProbabilityMeasure μ]
    (E : Set (GridSpace d)) (hE : IsCompact E) (hEfull : μ Eᶜ=0)
    (hEunit : ∀ x∈E,‖x‖ ≤ 1) (s : NNReal) (hqs : ((d-2 : ℕ) : ℝ) < (s : ℝ))
    (hsdim : (s : ENNReal) < HarmonicMeasure.upperHausdorffDim μ) :
    ∃ F : Set (GridSpace d),IsCompact F ∧ F⊆E ∧ μ F≠0 ∧
      ∃ R : ℝ,0 < R ∧
      (∀ y∈F,∀ r : ℝ,0 < r → r < R → μ (Metric.ball y r)≤(ENNReal.ofReal r)^(s : ℝ)) ∧
      ∃ C : ℝ,0 < C ∧
      (∀ x r,0 < r → μ.real (F∩Metric.ball x r)≤C*r^(s : ℝ)) ∧
      ∃ (t : ℝ) (C0 : ℕ),((d-2 : ℕ) : ℝ) < t ∧ t < (s : ℝ) ∧ 1 ≤ C0 ∧
        ((s : ℝ)-t)*(C0 : ℝ) > (d : ℝ)+2 ∧
        ∃ c : ℝ,0 < c ∧ ∃ G : ℕ → Set (GridSpace d),
          (∀ n,MeasurableSet (G n) ∧ G n⊆F) ∧
          Tendsto (fun n => ProbabilityTheory.cond μ F (F\G n)) atTop (𝓝 0) ∧
          ∀ η : ℝ,0 < η → Nonempty
            (CertifiedApproximationSequence d (ProbabilityTheory.cond μ F) E F c G C0 η) := by
  have hsreal : (0 : ℝ) < s := (Nat.cast_nonneg (d-2)).trans_lt hqs
  have hs : (0 : NNReal) < s := by exact_mod_cast hsreal
  obtain ⟨F,hF,hFE,hFmass,R,hR,hLocal,hσ,hσfull,hσunit,A,hA,hσgrowth⟩ :=
    exists_compact_normalized_source_growth d μ E hE hEfull hEunit s hs hsdim
  letI : IsProbabilityMeasure (ProbabilityTheory.cond μ F) := hσ
  have hOriginal := original_restricted_real_ball_growth_of_cond_growth μ F hF.measurableSet
    hFmass A (s : ℝ) hA hσgrowth
  obtain ⟨t,hqt,hts⟩ := exists_between hqs
  obtain ⟨C0,hC0bound⟩ := exists_nat_gt (max (1 : ℝ) (((d : ℝ)+2)/((s : ℝ)-t)))
  have hC0one : 1 ≤ C0 := by
    have hb : (1 : ℝ) < C0 := (le_max_left _ _).trans_lt hC0bound
    exact_mod_cast hb.le
  have hC0gap : ((s : ℝ)-t)*(C0 : ℝ) > (d : ℝ)+2 := by
    have hRatio := (le_max_right (1 : ℝ) (((d : ℝ)+2)/((s : ℝ)-t))).trans_lt hC0bound
    have hb := (div_lt_iff₀ (sub_pos.mpr hts)).mp hRatio
    nlinarith only [hb]
  obtain ⟨c,hc,G,hG,hMiss,_hCap,hSeq⟩ := exists_source_certified_buffers d hd
    (ProbabilityTheory.cond μ F) E F hE hF.measurableSet hFE hσfull A (s : ℝ)
    hA hσgrowth hσunit t hqt hts C0 hC0gap
  exact ⟨F,hF,hFE,hFmass,R,hR,hLocal,A,hA,hOriginal,t,C0,hqt,hts,hC0one,hC0gap,
    c,hc,G,hG,hMiss,hSeq⟩

end HarmonicMeasure.Approximation
