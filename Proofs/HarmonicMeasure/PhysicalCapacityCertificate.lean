module

public import HarmonicMeasure.CapacityRadiusCertificate
public import HarmonicMeasure.PhysicalCapacityBandSums
public import HarmonicMeasure.CapacityBufferSequence

@[expose] public section


/-! Retained witnesses for the actual first qualifying physical capacity
bands. The radius certificate keeps every selected level and the actual
thin triple; its geometric buffer projection is derived here. Reversed,
empty clipped bands are handled without an endpoint-order assumption. -/
noncomputable section
open Filter Set Function MeasureTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation

theorem CapacityRadiusCertificate.geometric_buffers_Icc
    {d p q N : ℕ} {μ : Measure (GridSpace d)} {E Z : Set (GridSpace d)} {w : ℝ}
    (C : CapacityRadiusCertificate d μ E Z p (q-p) N w)
    (hd : 3 ≤ d) (hDw : capacityWeightBound d ≤ w)
    (horder : Z.Nonempty → p ≤ q) :
    IsOpen C.inner ∧ IsOpen C.middle ∧ IsOpen C.outer ∧ Z⊆C.inner ∧
      C.inner⊆C.middle ∧ C.middle⊆C.outer ∧
      C.outer⊆⋃ z : Z,Metric.ball (z : GridSpace d) (dyadicRadius p) ∧
      μ (C.outer\C.inner) ≤ ENNReal.ofReal (2/(N : ℝ)) ∧
      ∀ v∈C.middle,∀ y,y∉C.outer →
        ((2 : ℝ)^(w/capacityWeightBound d)-1)*dyadicRadius q ≤ dist y v := by
  obtain ⟨hU,hV,hW,hZU,hUV,hVW,hWb,hm,hbuffer⟩ := C.geometric_buffers hd hDw
  refine ⟨hU,hV,hW,hZU,hUV,hVW,hWb,hm,?_⟩
  intro v hv y hy
  have hnonempty : Z.Nonempty := by
    change v∈⋃ z : Z,Metric.ball (z : GridSpace d) (C.radius z (C.triple+1)) at hv
    obtain ⟨z,_⟩ := mem_iUnion.mp hv
    exact ⟨z,z.property⟩
  have hadd : p+(q-p)=q := Nat.add_sub_of_le (horder hnonempty)
  simpa only [hadd] using hbuffer v hv y hy

structure PhysicalCapacityCertificate (d : ℕ) (μ : Measure (GridSpace d))
    (E G : Set (GridSpace d)) (n M bwidth J N : ℕ) (w : ℝ) where
  classes : Fin J → Set (GridSpace d)
  measurable_subset : ∀ i,MeasurableSet (classes i) ∧ classes i⊆G
  disjoint : Pairwise (Disjoint on classes)
  union_eq : (⋃ i,classes i)=G
  threshold : ∀ i x,x∈classes i → ENNReal.ofReal (10*(N : ℝ)*w) ≤
    ∑ j∈physicalBandLevels n M bwidth i,normalizedCapacityTerm d E x 1 j
  earlier : ∀ i x,x∈classes i → ∀ k : Fin J,k < i →
    (∑ j∈physicalBandLevels n M bwidth k,normalizedCapacityTerm d E x 1 j) <
      ENNReal.ofReal (10*(N : ℝ)*w)
  nonempty_order : ∀ i,(classes i).Nonempty →
    physicalBandStart n bwidth i ≤ physicalBandLastLevel n M bwidth i
  radii : ∀ i,CapacityRadiusCertificate d μ E (classes i)
    (physicalBandStart n bwidth i)
    (physicalBandLastLevel n M bwidth i-physicalBandStart n bwidth i) N w

namespace PhysicalCapacityCertificate
variable {d n M bwidth J N : ℕ} {μ : Measure (GridSpace d)}
  {E G : Set (GridSpace d)} {w : ℝ}

def inner (C : PhysicalCapacityCertificate d μ E G n M bwidth J N w) (i : Fin J) :=
  (C.radii i).inner
def middle (C : PhysicalCapacityCertificate d μ E G n M bwidth J N w) (i : Fin J) :=
  (C.radii i).middle
def outer (C : PhysicalCapacityCertificate d μ E G n M bwidth J N w) (i : Fin J) :=
  (C.radii i).outer

theorem hasBandBuffers (C : PhysicalCapacityCertificate d μ E G n M bwidth J N w)
    (hd : 3 ≤ d) (hDw : capacityWeightBound d ≤ w) :
    HasBandBuffers μ J G (physicalBandSmallRadius n M bwidth)
      (physicalBandLargeRadius n bwidth) ((2 : ℝ)^(w/capacityWeightBound d)) N
      C.classes C.inner C.middle C.outer := by
  refine ⟨C.measurable_subset,C.disjoint,C.union_eq,?_⟩
  intro i
  exact (C.radii i).geometric_buffers_Icc hd hDw (C.nonempty_order i)
end PhysicalCapacityCertificate

theorem exists_physical_capacity_certificate (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (GridSpace d)) [IsProbabilityMeasure μ]
    (E : Set (GridSpace d)) (hE : IsCompact E) (n M bwidth J N : ℕ)
    (hbwidth : 0 < bwidth) (hJ : 0 < J) (hN : 0 < N) (hcover : M < n+J*bwidth)
    (w : ℝ) (hDw : capacityWeightBound d ≤ w)
    (G : Set (GridSpace d)) (hG : MeasurableSet G)
    (htotal : ∀ x∈G,ENNReal.ofReal ((J : ℝ)*(10*(N : ℝ)*w)) ≤
      ∑ j∈Finset.Icc n M,normalizedCapacityTerm d E x 1 j) :
    Nonempty (PhysicalCapacityCertificate d μ E G n M bwidth J N w) := by
  have hw : 0 < w := (capacityWeightBound_pos d hd).trans_le hDw
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨Z,hZ,hdisj,hunion,hband⟩ := exists_borel_physical_capacity_band_classes
    d hd E hE n M bwidth J hbwidth hJ hcover (10*(N : ℝ)*w) (by positivity) G hG htotal
  have horder (i : Fin J) : (Z i).Nonempty →
      physicalBandStart n bwidth i ≤ physicalBandLastLevel n M bwidth i := by
    rintro ⟨x,hx⟩
    obtain ⟨j,hj⟩ := (hband i x hx).1.1
    exact (Finset.mem_Icc.mp hj).1.trans (Finset.mem_Icc.mp hj).2
  have hcert (i : Fin J) := exists_capacity_radius_certificate d hd μ E (Z i)
    (physicalBandStart n bwidth i)
    (physicalBandLastLevel n M bwidth i-physicalBandStart n bwidth i) N hN w hDw
    (by
      intro x hx
      have hb := (hband i x hx).2.1
      have hadd := Nat.add_sub_of_le (horder i ⟨x,hx⟩)
      simpa only [hadd,physicalBandLevels] using hb)
  exact ⟨⟨Z,hZ,hdisj,hunion,(fun i x hx => (hband i x hx).2.1),
    (fun i x hx => (hband i x hx).2.2),horder,fun i => Classical.choice (hcert i)⟩⟩

end HarmonicMeasure.Approximation
