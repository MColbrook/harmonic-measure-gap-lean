module

public import HarmonicMeasure.PhysicalFineSites
public import HarmonicMeasure.DyadicCapacityRichMass

@[expose] public section


/-! Actual fine mesh balls cover asymptotically full probability mass.
The covering sets consist of the literal recursively constructed fine sites,
not an assumed finite point family or an abstract assigned-mass estimate. -/
noncomputable section
open Filter Set Function MeasureTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

def actualFineCover (E : Set X) (J : ℕ) (V : Fin J → Set X) (h : Fin J → NNReal) : Set X :=
  ⋃ i : Fin J,⋃ z∈fineSites E (extendBandSets J V) (extendBandMesh J h) i.val,
    Metric.closedBall z (h i : ℝ)

 theorem isClosed_actualFineCover (E : Set X) (hE : TotallyBounded E)
    (J : ℕ) (V : Fin J → Set X) (h : Fin J → NNReal) (hh : ∀ i,h i≠0) :
    IsClosed (actualFineCover E J V h) := by
  apply isClosed_iUnion_of_finite
  intro i
  exact (fineSites_finite E hE (extendBandSets J V) (extendBandMesh J h)
    (extendBandMesh_ne_zero J h hh) i.val).isClosed_biUnion (fun _ _ => Metric.isClosed_closedBall)

 theorem actualFineCover_contains_bufferTrim (d : ℕ) (μ : Measure (GridSpace d))
    (E F G : Set (GridSpace d)) (hE : IsCompact E) (hFE : F⊆E) (hGF : G⊆F)
    (J n M bw N : ℕ) (A : ℝ) (hA : 5≤A) (Z U V W : Fin J → Set (GridSpace d))
    (hb : HasBandBuffers μ J G (physicalBandSmallRadius n M bw)
      (physicalBandLargeRadius n bw) A N Z U V W) :
    bufferTrim J F U W⊆actualFineCover E J V (physicalBandMesh n M bw) := by
  intro x hx
  have hclasses := leastCoverClass_union J (bufferTrim J F U W) U (fun x hx => hx.1.2)
  rw [←hclasses] at hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨z,hz,hxz⟩ := ((actual_physical_fine_sites d μ E F G hE hFE hGF J n M bw N A hA Z U V W hb) i).2.1 x hi
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨z,mem_iUnion.mpr ⟨hz,hxz⟩⟩⟩

 theorem probability_good_mass_tendsto_one_eventually (μ : Measure X) [IsProbabilityMeasure μ]
    (F : Set X) (hFfull : μ Fᶜ=0) (G : ℕ → Set X)
    (hG : ∀ᶠ n in atTop,MeasurableSet (G n))
    (hmiss : Tendsto (fun n => μ (F\G n)) atTop (𝓝 0)) :
    Tendsto (fun n => μ (G n)) atTop (𝓝 1) := by
  have hid : ∀ᶠ n in atTop,1-μ (G n)=μ (F\G n) := by
    apply hG.mono
    intro n hn
    have hi : μ (F\G n)=μ (G n)ᶜ := by
      change μ (F∩(G n)ᶜ)=μ (G n)ᶜ
      rw [inter_comm]
      exact measure_inter_conull hFfull
    rw [hi,measure_compl hn (measure_ne_top μ _),measure_univ]
  apply (ENNReal.tendsto_const_sub_nhds_zero_iff (by simp : (1 : ℝ≥0∞)≠∞)
    (fun n => by simpa only [measure_univ] using measure_mono (μ := μ) (subset_univ (G n)))).mp
  exact hmiss.congr' (hid.mono (fun _ hn => hn.symm))

 theorem actualFineCover_mass_tendsto_one (d : ℕ) (hd : 3≤d)
    (μ : Measure (GridSpace d)) [IsProbabilityMeasure μ]
    (E F : Set (GridSpace d)) (hE : IsCompact E) (hFE : F⊆E) (hFfull : μ Fᶜ=0)
    (c : ℝ) (hc : 0<c) (J : ℕ) (hJ : 0<J) (C0 : ℕ) (bw : ℕ → ℕ)
    (G : ℕ → Set (GridSpace d)) (hGF : ∀ n,G n⊆F)
    (Z U V W : ℕ → Fin J → Set (GridSpace d))
    (hdata : ∀ᶠ n in atTop,HasBandBuffers μ J (G n)
      (physicalBandSmallRadius n (C0*n) (bw n)) (physicalBandLargeRadius n (bw n))
      ((2 : ℝ)^(bufferWeight c J n/capacityWeightBound d)) (bufferCount n)
      (Z n) (U n) (V n) (W n) ∧ MeasurableSet (bufferTrim J F (U n) (W n)))
    (hmiss : Tendsto (fun n => μ (F\bufferTrim J F (U n) (W n))) atTop (𝓝 0)) :
    Tendsto (fun n => μ (actualFineCover E J (V n) (physicalBandMesh n (C0*n) (bw n))))
      atTop (𝓝 1) := by
  have htrim := probability_good_mass_tendsto_one_eventually μ F hFfull
    (fun n => bufferTrim J F (U n) (W n)) (hdata.mono (fun _ hn => hn.2)) hmiss
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' htrim tendsto_const_nhds
  · filter_upwards [hdata,(bufferRatio_tendsto_atTop c hc J hJ _
      (capacityWeightBound_pos d hd)).eventually_ge_atTop 5] with n hn hA
    exact measure_mono (actualFineCover_contains_bufferTrim d μ E F (G n) hE hFE (hGF n)
      J n (C0*n) (bw n) (bufferCount n) _ hA (Z n) (U n) (V n) (W n) hn.1)
  · apply Eventually.of_forall
    intro n
    simpa only [measure_univ] using measure_mono (μ := μ) (subset_univ
      (actualFineCover E J (V n) (physicalBandMesh n (C0*n) (bw n))))

end HarmonicMeasure.Approximation
