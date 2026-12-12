module

public import HarmonicMeasure.PhysicalCapacityCertificate
public import HarmonicMeasure.DyadicCapacityRich

@[expose] public section


/-! Actual capacity-certified stages on a genuine cofinal tail. The
positive capacity-rich constant and sets precede eta, and every new stage
retains the selected radii and thin triple, with no dummy initial stage. -/
noncomputable section
open Filter Set Function MeasureTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation

theorem exists_certified_capacity_sequence (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (GridSpace d)) [IsProbabilityMeasure μ]
    (E F : Set (GridSpace d)) (hE : IsCompact E) (hF : MeasurableSet F)
    (c : ℝ) (hc : 0 < c) (G : ℕ → Set (GridSpace d))
    (hG : ∀ n,MeasurableSet (G n))
    (hmiss : Tendsto (fun n => μ (F\G n)) atTop (𝓝 0))
    (C0 : ℕ) (hcap : ∀ n : ℕ,2 ≤ n → ∀ x∈G n,
      ENNReal.ofReal (c*(n : ℝ)/(Real.log (n : ℝ)/Real.log 2)^3) ≤
        ∑ j∈Finset.Icc n (C0*n),normalizedCapacityTerm d E x 1 j)
    (η : ℝ) (hη : 0 < η) :
    ∃ (J : ℕ) (hJ : 0 < J) (bw : ℕ → ℕ),
      (J : ℝ) ≤ ((C0 : ℝ)+1)/η+2 ∧
      (∀ n,0 < bw n ∧ (bw n : ℝ) ≤ η*(n : ℝ)+2) ∧
      (∀ n : ℕ,0 < n → C0*n < n+J*bw n) ∧
      ∃ n0 : ℕ,
      ∃ C : ∀ j,PhysicalCapacityCertificate d μ E (G (j+n0))
        (j+n0) (C0*(j+n0)) (bw (j+n0)) J (bufferCount (j+n0))
        (bufferWeight c J (j+n0)),
      (∀ j,2 ≤ j+n0 ∧ 0 < bufferCount (j+n0) ∧
        capacityWeightBound d ≤ bufferWeight c J (j+n0) ∧
        HasBandBuffers μ J (G (j+n0))
          (physicalBandSmallRadius (j+n0) (C0*(j+n0)) (bw (j+n0)))
          (physicalBandLargeRadius (j+n0) (bw (j+n0)))
          ((2 : ℝ)^(bufferWeight c J (j+n0)/capacityWeightBound d))
          (bufferCount (j+n0)) (C j).classes (C j).inner (C j).middle (C j).outer) ∧
      (∀ j,MeasurableSet (bufferTrim J F (C j).inner (C j).outer) ∧
        μ (F\bufferTrim J F (C j).inner (C j).outer) ≤ μ (F\G (j+n0))+
          ENNReal.ofReal (2*(J : ℝ)/(bufferCount (j+n0) : ℝ))) ∧
      Tendsto (fun j => μ (F\bufferTrim J F (C j).inner (C j).outer)) atTop (𝓝 0) := by
  obtain ⟨J,hJ,hJbound,bw,hbw,hcover⟩ := exists_dyadic_band_parameters C0 η hη
  have hD := capacityWeightBound_pos d hd
  have hvalid : ∀ᶠ n in atTop,2 ≤ n ∧ 0 < bufferCount n ∧
      capacityWeightBound d ≤ bufferWeight c J n := by
    filter_upwards [eventually_ge_atTop 2,bufferParameters_eventually_admissible c hc J hJ _ hD] with n hn hb
    exact ⟨hn,hb.1,hb.2.1⟩
  obtain ⟨n0,hall⟩ := eventually_atTop.mp hvalid
  have ht (j : ℕ) := hall (j+n0) (by omega : n0 ≤ j+n0)
  have hex (j : ℕ) : Nonempty (PhysicalCapacityCertificate d μ E (G (j+n0))
      (j+n0) (C0*(j+n0)) (bw (j+n0)) J (bufferCount (j+n0))
      (bufferWeight c J (j+n0))) := by
    have hNreal : (0 : ℝ) < bufferCount (j+n0) := by exact_mod_cast (ht j).2.1
    have hJreal : (0 : ℝ) < J := by exact_mod_cast hJ
    have heq : (J : ℝ)*(10*(bufferCount (j+n0) : ℝ)*bufferWeight c J (j+n0))=
        c*((j+n0 : ℕ) : ℝ)/(Real.log ((j+n0 : ℕ) : ℝ)/Real.log 2)^3 := by
      dsimp only [bufferWeight]
      field_simp
    exact exists_physical_capacity_certificate d hd μ E hE (j+n0) (C0*(j+n0))
      (bw (j+n0)) J (bufferCount (j+n0)) (hbw (j+n0)).1 hJ (ht j).2.1
      (hcover (j+n0) (by have := (ht j).1;omega))
      (bufferWeight c J (j+n0)) (ht j).2.2 (G (j+n0)) (hG (j+n0))
      (fun x hx => by rw [heq];exact hcap (j+n0) (ht j).1 x hx)
  let C := fun j => Classical.choice (hex j)
  have hbuffers (j : ℕ) := (C j).hasBandBuffers hd (ht j).2.2
  have htrim (j : ℕ) : MeasurableSet (bufferTrim J F (C j).inner (C j).outer) ∧
      μ (F\bufferTrim J F (C j).inner (C j).outer) ≤ μ (F\G (j+n0))+
        ENNReal.ofReal (2*(J : ℝ)/(bufferCount (j+n0) : ℝ)) := by
    have hb := hbuffers j
    have hU (i : Fin J) := (hb.2.2.2 i).1.measurableSet
    have hW (i : Fin J) := (hb.2.2.2 i).2.2.1.measurableSet
    have hcoverG : G (j+n0)⊆⋃ i,(C j).inner i := by
      intro x hx
      rw [←(C j).union_eq] at hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨i,(hb.2.2.2 i).2.2.2.1 hi⟩
    have hm (i : Fin J) : μ ((C j).outer i\(C j).inner i) ≤
        ENNReal.ofReal (2/(bufferCount (j+n0) : ℝ)) := by
      obtain ⟨_,_,_,_,_,_,_,hm,_⟩ := hb.2.2.2 i
      exact hm
    exact ⟨measurableSet_bufferTrim J F hF _ _ hU hW,
      measure_bufferTrim_compl_le_of_bound μ J (bufferCount (j+n0)) F (G (j+n0))
        _ _ hcoverG hm⟩
  refine ⟨J,hJ,bw,hJbound,hbw,hcover,n0,C,
    (fun j => ⟨(ht j).1,(ht j).2.1,(ht j).2.2,hbuffers j⟩),htrim,?_⟩
  have hup : Tendsto (fun n => μ (F\G n)+ENNReal.ofReal (2*(J : ℝ)/(bufferCount n : ℝ)))
      atTop (𝓝 0) := by simpa only [add_zero] using hmiss.add (bufferLoss_ennreal_tendsto_zero J)
  have htail := hup.comp (tendsto_add_atTop_nat n0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
    (Eventually.of_forall (fun _ => bot_le)) (Eventually.of_forall (fun j => (htrim j).2))

end HarmonicMeasure.Approximation
