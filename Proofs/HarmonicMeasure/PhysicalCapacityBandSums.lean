module

public import HarmonicMeasure.PhysicalDyadicBands
public import HarmonicMeasure.CapacityBandSums

@[expose] public section


/-! Exact physical-band form of the first qualifying capacity classes.
The last index is clipped to M and is the actual smallest-band radius.
The earlier half-open fibre and this literal closed integer band coincide. -/
noncomputable section
open Filter Set Function MeasureTheory
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation

 theorem capacityBandSum_eq_physicalBandSum (d : ℕ) (E : Set (GridSpace d))
    (n M w J : ℕ) (hw : 0<w) (hJ : 0<J) (hcover : M<n+J*w)
    (i : Fin J) (x : GridSpace d) :
    capacityBandSum d E (Finset.Icc n M) (levelBandIndex n w J hJ) i x=
      ∑ j∈physicalBandLevels n M w i,normalizedCapacityTerm d E x 1 j := by
  dsimp only [capacityBandSum]
  rw [levelBandFiber_eq_physicalBand n M w J hw hJ hcover i]

 theorem physicalBand_nonempty_of_capacity_threshold (d : ℕ) (E : Set (GridSpace d))
    (n M w J : ℕ) (hw : 0<w) (hJ : 0<J) (hcover : M<n+J*w)
    (i : Fin J) (x : GridSpace d) (W : ℝ) (hW : 0<W)
    (hb : ENNReal.ofReal W≤capacityBandSum d E (Finset.Icc n M) (levelBandIndex n w J hJ) i x) :
    (physicalBandLevels n M w i).Nonempty := by
  apply Finset.nonempty_iff_ne_empty.mpr
  intro hempty
  rw [capacityBandSum_eq_physicalBandSum d E n M w J hw hJ hcover i x,
    hempty,Finset.sum_empty] at hb
  exact not_lt_of_ge hb (ENNReal.ofReal_pos.mpr hW)

 theorem exists_borel_physical_capacity_band_classes (d : ℕ) (hd : 3≤d)
    (E : Set (GridSpace d)) (hE : IsCompact E) (n M w J : ℕ)
    (hw : 0<w) (hJ : 0<J) (hcover : M<n+J*w) (W : ℝ) (hW : 0<W)
    (G : Set (GridSpace d)) (hG : MeasurableSet G)
    (htotal : ∀ x∈G,ENNReal.ofReal ((J : ℝ)*W)≤
      ∑ j∈Finset.Icc n M,normalizedCapacityTerm d E x 1 j) :
    ∃ A : Fin J → Set (GridSpace d),(∀ i,MeasurableSet (A i) ∧ A i⊆G) ∧
      Pairwise (Disjoint on A) ∧ (⋃ i,A i)=G ∧
      ∀ i x,x∈A i →
        ((physicalBandLevels n M w i).Nonempty ∧
          0<physicalBandSmallRadius n M w i ∧
          physicalBandSmallRadius n M w i≤physicalBandLargeRadius n w i ∧
          dyadicRadius M≤physicalBandSmallRadius n M w i ∧
          physicalBandLargeRadius n w i≤dyadicRadius n) ∧
        ENNReal.ofReal W≤∑ j∈physicalBandLevels n M w i,normalizedCapacityTerm d E x 1 j ∧
        ∀ k : Fin J,k < i →
          (∑ j∈physicalBandLevels n M w k,normalizedCapacityTerm d E x 1 j)<ENNReal.ofReal W := by
  obtain ⟨A,hA,hdisj,hunion,hbound⟩ := exists_borel_capacity_band_classes d hd E hE
    (Finset.Icc n M) J hJ (levelBandIndex n w J hJ) W hW.le G hG htotal
  refine ⟨A,hA,hdisj,hunion,?_⟩
  intro i x hx
  have hb := hbound i x hx
  have hne := physicalBand_nonempty_of_capacity_threshold d E n M w J hw hJ hcover i x W hW hb.1
  obtain ⟨j,hj⟩ := hne
  obtain ⟨hp,hM,hmin,hmax,hN⟩ := physicalBand_radius_bounds n M w i hj
  refine ⟨⟨⟨j,hj⟩,hp,physicalBand_small_le_large_of_nonempty n M w i ⟨j,hj⟩,hM,hN⟩,?_,?_⟩
  · rw [←capacityBandSum_eq_physicalBandSum d E n M w J hw hJ hcover i x]
    exact hb.1
  · intro k hki
    rw [←capacityBandSum_eq_physicalBandSum d E n M w J hw hJ hcover k x]
    exact hb.2 k hki

end HarmonicMeasure.Approximation
