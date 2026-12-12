module

public import HarmonicMeasure.CertifiedCapacitySequence
public import HarmonicMeasure.SourceGrowthData
public import HarmonicMeasure.CoarseAssignedMass

@[expose] public section


/-! The capacity-certified sequence is genuinely constructed from source
growth, or from the original probability's actual upper Hausdorff dimension.
The conditional source is kept distinct from the original measure. The
positive rich constant and Borel good sets are chosen before every eta;
selected radius triples remain present in every valid new stage. -/
noncomputable section
open Filter Set Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace HarmonicMeasure.Approximation

structure CertifiedApproximationSequence (d : ℕ) (μ : Measure (GridSpace d))
    (E F : Set (GridSpace d)) (c : ℝ) (G : ℕ → Set (GridSpace d))
    (C0 : ℕ) (η : ℝ) where
  bands : ℕ
  bands_pos : 0 < bands
  bandwidth : ℕ → ℕ
  bands_bound : (bands : ℝ) ≤ ((C0 : ℝ)+1)/η+2
  bandwidth_bound : ∀ n,0 < bandwidth n ∧ (bandwidth n : ℝ) ≤ η*(n : ℝ)+2
  bands_cover : ∀ n : ℕ,0 < n → C0*n < n+bands*bandwidth n
  shift : ℕ
  stage : ∀ j,PhysicalCapacityCertificate d μ E (G (j+shift))
    (j+shift) (C0*(j+shift)) (bandwidth (j+shift)) bands (bufferCount (j+shift))
    (bufferWeight c bands (j+shift))
  admissible : ∀ j,2 ≤ j+shift ∧ 0 < bufferCount (j+shift) ∧
    capacityWeightBound d ≤ bufferWeight c bands (j+shift)
  trim_measurable : ∀ j,MeasurableSet (bufferTrim bands F (stage j).inner (stage j).outer)
  trim_mass_bound : ∀ j,
    μ (F\bufferTrim bands F (stage j).inner (stage j).outer) ≤ μ (F\G (j+shift))+
      ENNReal.ofReal (2*(bands : ℝ)/(bufferCount (j+shift) : ℝ))
  missing_tendsto_zero :
    Tendsto (fun j => μ (F\bufferTrim bands F (stage j).inner (stage j).outer)) atTop (𝓝 0)

theorem exists_certified_approximation_sequence (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (GridSpace d)) [IsProbabilityMeasure μ]
    (E F : Set (GridSpace d)) (hE : IsCompact E) (hF : MeasurableSet F)
    (c : ℝ) (hc : 0 < c) (G : ℕ → Set (GridSpace d))
    (hG : ∀ n,MeasurableSet (G n))
    (hmiss : Tendsto (fun n => μ (F\G n)) atTop (𝓝 0))
    (C0 : ℕ) (hcap : ∀ n : ℕ,2 ≤ n → ∀ x∈G n,
      ENNReal.ofReal (c*(n : ℝ)/(Real.log (n : ℝ)/Real.log 2)^3) ≤
        ∑ j∈Finset.Icc n (C0*n),normalizedCapacityTerm d E x 1 j)
    (η : ℝ) (hη : 0 < η) :
    Nonempty (CertifiedApproximationSequence d μ E F c G C0 η) := by
  obtain ⟨J,hJ,bw,hJbound,hbw,hcover,n0,C,hvalid,htrim,hlim⟩ :=
    exists_certified_capacity_sequence d hd μ E F hE hF c hc G hG hmiss C0 hcap η hη
  exact ⟨⟨J,hJ,bw,hJbound,hbw,hcover,n0,C,
    (fun j => ⟨(hvalid j).1,(hvalid j).2.1,(hvalid j).2.2.1⟩),
    (fun j => (htrim j).1),(fun j => (htrim j).2),hlim⟩⟩

theorem exists_source_certified_buffers (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (GridSpace d)) [IsProbabilityMeasure μ]
    (E F : Set (GridSpace d)) (hE : IsCompact E) (hF : MeasurableSet F)
    (hFE : F⊆E) (hFfull : μ Fᶜ=0) (C s : ℝ) (hC : 0 < C)
    (hg : ∀ x r,0 < r → μ (Metric.ball x r) ≤ ENNReal.ofReal (C*r^s))
    (hcarried : ∀ᵐ x ∂μ,‖x‖ ≤ 1) (t : ℝ) (hqt : ((d-2 : ℕ) : ℝ) < t) (hst : t < s)
    (C0 : ℕ) (hC0 : (s-t)*(C0 : ℝ) > (d : ℝ)+2) :
    ∃ c : ℝ,0 < c ∧ ∃ G : ℕ → Set (GridSpace d),
      (∀ n,MeasurableSet (G n) ∧ G n⊆F) ∧
      Tendsto (fun n => μ (F\G n)) atTop (𝓝 0) ∧
      (∀ n : ℕ,2 ≤ n → ∀ x∈G n,
        ENNReal.ofReal (c*(n : ℝ)/(Real.log (n : ℝ)/Real.log 2)^3) ≤
          ∑ j∈Finset.Icc n (C0*n),normalizedCapacityTerm d E x 1 j) ∧
      ∀ η : ℝ,0 < η → Nonempty (CertifiedApproximationSequence d μ E F c G C0 η) := by
  obtain ⟨c,hc,G,hG,hmiss,hcap⟩ := exists_borel_capacity_rich_sets d hd μ E F
    hE.isClosed.measurableSet hF hFE hFfull C s hC hg hcarried t hqt hst C0 hC0
  have hactual : ∀ n : ℕ,2 ≤ n → ∀ x∈G n,
      ENNReal.ofReal (c*(n : ℝ)/(Real.log (n : ℝ)/Real.log 2)^3) ≤
        ∑ j∈Finset.Icc n (C0*n),normalizedCapacityTerm d E x 1 j := by
    intro n hn x hx
    simpa only [normalizedCapacityTerm,one_mul] using hcap n hn x hx
  refine ⟨c,hc,G,hG,hmiss,hactual,?_⟩
  intro η hη
  exact exists_certified_approximation_sequence d hd μ E F hE hF c hc G
    (fun n => (hG n).1) hmiss C0 hactual η hη

theorem CertifiedApproximationSequence.original_measure_limits
    {d C0 : ℕ} {μ : Measure (GridSpace d)} [IsProbabilityMeasure μ]
    {E F : Set (GridSpace d)} {c η : ℝ} {G : ℕ → Set (GridSpace d)}
    (C : CertifiedApproximationSequence d (ProbabilityTheory.cond μ F) E F c G C0 η)
    (hE : MeasurableSet E) (hEfull : μ Eᶜ=0) (hF : IsClosed F)
    (hFne : F.Nonempty) (hFmass : μ F≠0) :
    Tendsto (fun j => μ (F\bufferTrim C.bands F (C.stage j).inner (C.stage j).outer)) atTop (𝓝 0) ∧
    ∀ δ : ℕ → ℝ,Tendsto δ atTop (𝓝 0) →
      Tendsto (fun j => μ (bufferTrim C.bands F (C.stage j).inner (C.stage j).outer∪
        coarseAvailable E F (δ j))) atTop (𝓝 1) := by
  have horig := original_missing_mass_tendsto_zero_of_cond μ F hF.measurableSet hFmass
    (fun j => bufferTrim C.bands F (C.stage j).inner (C.stage j).outer) C.missing_tendsto_zero
  refine ⟨horig,?_⟩
  intro δ hδ
  exact assigned_domain_mass_tendsto_one μ E F hE hEfull hF hFne δ hδ _
    (Eventually.of_forall C.trim_measurable) horig

theorem exists_original_measure_certified_buffers (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (GridSpace d)) [IsProbabilityMeasure μ]
    (E : Set (GridSpace d)) (hE : IsCompact E) (hEfull : μ Eᶜ=0)
    (hEunit : ∀ x∈E,‖x‖ ≤ 1) (s : NNReal) (hqs : ((d-2 : ℕ) : ℝ) < (s : ℝ))
    (hsdim : (s : ENNReal) < HarmonicMeasure.upperHausdorffDim μ) :
    ∃ F : Set (GridSpace d),IsCompact F ∧ F⊆E ∧ μ F≠0 ∧
      ∃ (t : ℝ) (C0 : ℕ),((d-2 : ℕ) : ℝ) < t ∧ t < (s : ℝ) ∧
        ((s : ℝ)-t)*(C0 : ℝ) > (d : ℝ)+2 ∧
        ∃ c : ℝ,0 < c ∧ ∃ G : ℕ → Set (GridSpace d),
          (∀ n,MeasurableSet (G n) ∧ G n⊆F) ∧
          Tendsto (fun n => ProbabilityTheory.cond μ F (F\G n)) atTop (𝓝 0) ∧
          ∀ η : ℝ,0 < η →
            ∃ C : CertifiedApproximationSequence d (ProbabilityTheory.cond μ F) E F c G C0 η,
            Tendsto (fun j => μ (F\bufferTrim C.bands F (C.stage j).inner (C.stage j).outer)) atTop (𝓝 0) ∧
            ∀ δ : ℕ → ℝ,Tendsto δ atTop (𝓝 0) →
              Tendsto (fun j => μ (bufferTrim C.bands F (C.stage j).inner (C.stage j).outer∪
                coarseAvailable E F (δ j))) atTop (𝓝 1) := by
  have hsreal : (0 : ℝ) < s := (Nat.cast_nonneg (d-2)).trans_lt hqs
  have hs : (0 : NNReal) < s := by exact_mod_cast hsreal
  obtain ⟨F,hF,hFE,hFmass,R,hR,hgrowth,hσ,hσfull,hσunit,C,hC,hσgrowth⟩ :=
    exists_compact_normalized_source_growth d μ E hE hEfull hEunit s hs hsdim
  haveI : IsProbabilityMeasure (ProbabilityTheory.cond μ F) := hσ
  obtain ⟨t,hqt,hts⟩ := exists_between hqs
  obtain ⟨C0,hC0'⟩ := exists_nat_gt (((d : ℝ)+2)/((s : ℝ)-t))
  have hC0 : ((s : ℝ)-t)*(C0 : ℝ) > (d : ℝ)+2 := by
    have hb := (div_lt_iff₀ (sub_pos.mpr hts)).mp hC0'
    nlinarith only [hb]
  obtain ⟨c,hc,G,hG,hmiss,_hcap,hseq⟩ := exists_source_certified_buffers d hd
    (ProbabilityTheory.cond μ F) E F hE hF.isClosed.measurableSet hFE hσfull C (s : ℝ)
    hC hσgrowth hσunit t hqt hts C0 hC0
  have hFne : F.Nonempty := by
    by_contra hn
    exact hFmass (by rw [Set.not_nonempty_iff_eq_empty.mp hn,measure_empty])
  refine ⟨F,hF,hFE,hFmass,t,C0,hqt,hts,hC0,c,hc,G,hG,hmiss,?_⟩
  intro η hη
  let C := Classical.choice (hseq η hη)
  exact ⟨C,C.original_measure_limits hE.isClosed.measurableSet hEfull hF.isClosed hFne hFmass⟩

end HarmonicMeasure.Approximation
