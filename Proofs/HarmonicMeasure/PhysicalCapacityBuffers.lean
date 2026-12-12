module

public import HarmonicMeasure.PhysicalCapacityBandSums
public import HarmonicMeasure.CapacityBufferedIcc

@[expose] public section


/-! Actual first capacity-band classes and their open buffer covers.
The literal smallest and largest dyadic radii are retained, including
clipped last bands and empty classes. -/
noncomputable section
open Filter Set Function MeasureTheory
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation

 theorem exists_physical_capacity_band_buffers (d : ℕ) (hd : 3≤d)
    (μ : Measure (GridSpace d)) [IsProbabilityMeasure μ]
    (E : Set (GridSpace d)) (hE : IsCompact E) (n M bwidth J N : ℕ)
    (hbwidth : 0<bwidth) (hJ : 0<J) (hN : 0<N) (hcover : M<n+J*bwidth)
    (w : ℝ) (hDw : capacityWeightBound d≤w)
    (G : Set (GridSpace d)) (hG : MeasurableSet G)
    (htotal : ∀ x∈G,ENNReal.ofReal ((J : ℝ)*(10*(N : ℝ)*w))≤
      ∑ j∈Finset.Icc n M,normalizedCapacityTerm d E x 1 j) :
    ∃ Z U V W : Fin J → Set (GridSpace d),
      (∀ i,MeasurableSet (Z i) ∧ Z i⊆G) ∧ Pairwise (Disjoint on Z) ∧ (⋃ i,Z i)=G ∧
      ∀ i,IsOpen (U i) ∧ IsOpen (V i) ∧ IsOpen (W i) ∧ Z i⊆U i ∧ U i⊆V i ∧ V i⊆W i ∧
        W i⊆⋃ z : Z i,Metric.ball (z : GridSpace d) (physicalBandLargeRadius n bwidth i) ∧
        μ (W i\U i)≤ENNReal.ofReal (2/(N : ℝ)) ∧
        ∀ v∈V i,∀ y,y∉W i →
          ((2 : ℝ)^(w/capacityWeightBound d)-1)*physicalBandSmallRadius n M bwidth i≤dist y v := by
  have hw : 0<w := (capacityWeightBound_pos d hd).trans_le hDw
  have hNreal : (0 : ℝ)<N := by exact_mod_cast hN
  obtain ⟨Z,hZ,hdisj,hunion,hband⟩ := exists_borel_physical_capacity_band_classes
    d hd E hE n M bwidth J hbwidth hJ hcover (10*(N : ℝ)*w) (by positivity) G hG htotal
  have hex (i : Fin J) := exists_capacity_buffered_cover_Icc d hd μ E (Z i)
    (physicalBandStart n bwidth i) (physicalBandLastLevel n M bwidth i) N hN w hDw
    (fun x hx => (hband i x hx).2.1)
  choose U V W hU hV hW hZU hUV hVW hWball hmass hbuffer using hex
  exact ⟨Z,U,V,W,hZ,hdisj,hunion,fun i =>
    ⟨hU i,hV i,hW i,hZU i,hUV i,hVW i,hWball i,hmass i,hbuffer i⟩⟩

end HarmonicMeasure.Approximation
