module

public import HarmonicMeasure.PhysicalCapacityBuffers
public import HarmonicMeasure.BufferedRetainedMass
public import HarmonicMeasure.ApproximationParameterLimits
public import HarmonicMeasure.DyadicBands

@[expose] public section


/-! Capacity-rich scale sums construct full sequences of actual open buffers.
The literal manuscript parameters make the discarded mass tend to zero.
No thin-annulus, geometric-buffer, or retained-mass conclusion is a premise. -/
noncomputable section
open Filter Set Function MeasureTheory
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

def HasBandBuffers (μ : Measure X) (J : ℕ) (G : Set X) (h b : Fin J → ℝ)
    (A : ℝ) (N : ℕ) (Z U V W : Fin J → Set X) : Prop :=
  (∀ i,MeasurableSet (Z i) ∧ Z i⊆G) ∧ Pairwise (Disjoint on Z) ∧ (⋃ i,Z i)=G ∧
    ∀ i,IsOpen (U i) ∧ IsOpen (V i) ∧ IsOpen (W i) ∧ Z i⊆U i ∧ U i⊆V i ∧ V i⊆W i ∧
      W i⊆⋃ z : Z i,Metric.ball (z : X) (b i) ∧
      μ (W i\U i)≤ENNReal.ofReal (2/(N : ℝ)) ∧
      ∀ v∈V i,∀ y,y∉W i → (A-1)*h i≤dist y v

private theorem eventually_choose_four {α β γ δ : Type*}
    [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ]
    (P : ℕ → α → β → γ → δ → Prop)
    (h : ∀ᶠ n in atTop,∃ a b c d,P n a b c d) :
    ∃ (a : ℕ → α) (b : ℕ → β) (c : ℕ → γ) (d : ℕ → δ),
      ∀ᶠ n in atTop,P n (a n) (b n) (c n) (d n) := by
  let p n : α×β×γ×δ := Classical.epsilon (fun p => P n p.1 p.2.1 p.2.2.1 p.2.2.2)
  refine ⟨fun n => (p n).1,fun n => (p n).2.1,fun n => (p n).2.2.1,
    fun n => (p n).2.2.2,h.mono ?_⟩
  intro n hn
  have hex : ∃ q : α×β×γ×δ,P n q.1 q.2.1 q.2.2.1 q.2.2.2 := by
    obtain ⟨a,b,c,d,habcd⟩ := hn
    exact ⟨⟨a,b,c,d⟩,habcd⟩
  exact Classical.epsilon_spec hex

 theorem exists_capacity_buffer_sequence (d : ℕ) (hd : 3≤d)
    (μ : Measure (GridSpace d)) [IsProbabilityMeasure μ]
    (E F : Set (GridSpace d)) (hE : IsCompact E) (hF : MeasurableSet F)
    (c : ℝ) (hc : 0<c) (G : ℕ → Set (GridSpace d))
    (hG : ∀ n,MeasurableSet (G n))
    (hmiss : Tendsto (fun n => μ (F\G n)) atTop (𝓝 0))
    (C0 : ℕ) (hcap : ∀ n : ℕ,2≤n → ∀ x∈G n,
      ENNReal.ofReal (c*(n : ℝ)/(Real.log (n : ℝ)/Real.log 2)^3)≤
        ∑ j∈Finset.Icc n (C0*n),normalizedCapacityTerm d E x 1 j)
    (η : ℝ) (hη : 0<η) :
    ∃ (J : ℕ) (hJ : 0<J) (bw : ℕ → ℕ),
      (J : ℝ)≤((C0 : ℝ)+1)/η+2 ∧
      (∀ n,0<bw n ∧ (bw n : ℝ)≤η*(n : ℝ)+2) ∧
      (∀ n : ℕ,0<n → C0*n<n+J*bw n) ∧
      ∃ Z U V W : ℕ → Fin J → Set (GridSpace d),
        (∀ᶠ n in atTop,HasBandBuffers μ J (G n)
          (physicalBandSmallRadius n (C0*n) (bw n)) (physicalBandLargeRadius n (bw n))
          ((2 : ℝ)^(bufferWeight c J n/capacityWeightBound d)) (bufferCount n)
          (Z n) (U n) (V n) (W n) ∧
          MeasurableSet (bufferTrim J F (U n) (W n)) ∧
          μ (F\bufferTrim J F (U n) (W n))≤μ (F\G n)+
            ENNReal.ofReal (2*(J : ℝ)/(bufferCount n : ℝ))) ∧
        Tendsto (fun n => μ (F\bufferTrim J F (U n) (W n))) atTop (𝓝 0) := by
  obtain ⟨J,hJ,hJbound,bw,hbw,hcover⟩ := exists_dyadic_band_parameters C0 η hη
  have hD := capacityWeightBound_pos d hd
  have hvalid : ∀ᶠ n in atTop,2≤n ∧ 0<bufferCount n ∧ capacityWeightBound d≤bufferWeight c J n := by
    filter_upwards [eventually_ge_atTop 2,bufferParameters_eventually_admissible c hc J hJ _ hD] with n hn hb
    exact ⟨hn,hb.1,hb.2.1⟩
  have hex : ∀ᶠ n in atTop,∃ Z U V W : Fin J → Set (GridSpace d),
      HasBandBuffers μ J (G n)
        (physicalBandSmallRadius n (C0*n) (bw n)) (physicalBandLargeRadius n (bw n))
        ((2 : ℝ)^(bufferWeight c J n/capacityWeightBound d)) (bufferCount n) Z U V W := by
    apply hvalid.mono
    intro n hn
    have hNreal : (0 : ℝ)<bufferCount n := by exact_mod_cast hn.2.1
    have hJreal : (0 : ℝ)<J := by exact_mod_cast hJ
    have heq : (J : ℝ)*(10*(bufferCount n : ℝ)*bufferWeight c J n)=
        c*(n : ℝ)/(Real.log (n : ℝ)/Real.log 2)^3 := by
      dsimp only [bufferWeight]
      field_simp
    exact exists_physical_capacity_band_buffers d hd μ E hE n (C0*n) (bw n) J (bufferCount n)
      (hbw n).1 hJ hn.2.1 (hcover n (by omega)) (bufferWeight c J n) hn.2.2 (G n) (hG n)
      (fun x hx => by rw [heq];exact hcap n hn.1 x hx)
  obtain ⟨Z,U,V,W,hdata⟩ := eventually_choose_four _ hex
  have hfull : ∀ᶠ n in atTop,HasBandBuffers μ J (G n)
      (physicalBandSmallRadius n (C0*n) (bw n)) (physicalBandLargeRadius n (bw n))
      ((2 : ℝ)^(bufferWeight c J n/capacityWeightBound d)) (bufferCount n)
      (Z n) (U n) (V n) (W n) ∧
      MeasurableSet (bufferTrim J F (U n) (W n)) ∧
      μ (F\bufferTrim J F (U n) (W n))≤μ (F\G n)+
        ENNReal.ofReal (2*(J : ℝ)/(bufferCount n : ℝ)) := by
    apply hdata.mono
    intro n hn
    rcases hn with ⟨hZ,hdisj,hunion,hb⟩
    have hU (i : Fin J) := (hb i).1.measurableSet
    have hW (i : Fin J) := (hb i).2.2.1.measurableSet
    have hcG : G n⊆⋃ i,U n i := by
      intro x hx
      rw [←hunion] at hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨i,(hb i).2.2.2.1 hi⟩
    have hm (i : Fin J) : μ (W n i\U n i)≤ENNReal.ofReal (2/(bufferCount n : ℝ)) := by
      obtain ⟨_,_,_,_,_,_,_,hm,_⟩ := hb i
      exact hm
    exact ⟨⟨hZ,hdisj,hunion,hb⟩,measurableSet_bufferTrim J F hF (U n) (W n) hU hW,
      measure_bufferTrim_compl_le_of_bound μ J (bufferCount n) F (G n) (U n) (W n) hcG hm⟩
  refine ⟨J,hJ,bw,hJbound,hbw,hcover,Z,U,V,W,hfull,?_⟩
  have hup : Tendsto (fun n => μ (F\G n)+ENNReal.ofReal (2*(J : ℝ)/(bufferCount n : ℝ)))
      atTop (𝓝 0) := by simpa only [add_zero] using hmiss.add (bufferLoss_ennreal_tendsto_zero J)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall (fun _ => bot_le)) (hfull.mono (fun _ hn => hn.2.2))

end HarmonicMeasure.Approximation
