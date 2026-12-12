module

public import HarmonicMeasure.ApproximationCentres
public import HarmonicMeasure.PhysicalMeshBounds

@[expose] public section


/-! Physical capacity-buffer data derive the exact geometry of the actual
single fine/coarse centre family. No centre-distance or mesh-order conclusion
is supplied as an abstract premise. -/
noncomputable section
open Filter Set Function MeasureTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation

 theorem physicalApproximation_mesh_small (d : ℕ) (E F : Set (GridSpace d))
    (J n M bw : ℕ) (hnM : n≤M) (hbw : 0<bw) (V : Fin J → Set (GridSpace d))
    (δ : ℝ) (k : NNReal) (hnk : dyadicRadius n≤(k : ℝ)) (hk1 : k≤1) :
    ∀ a : ApproximationIndex E F J V (physicalBandMesh n M bw) δ k,
      approximationMesh E F J V (physicalBandMesh n M bw) δ k a≤1 := by
  intro a
  rcases a with ⟨i,x⟩ | x
  · apply NNReal.coe_le_coe.mp
    change (physicalBandMesh n M bw i : ℝ)≤1
    have hkreal : (k : ℝ)≤1 := by exact_mod_cast hk1
    exact (physicalBandMesh_upper n M bw hnM hbw i).trans (hnk.trans hkreal)
  · exact hk1

 theorem physicalApproximationCentre_separation (d : ℕ) (μ : Measure (GridSpace d))
    (E F G : Set (GridSpace d)) (hE : IsCompact E) (hFE : F⊆E) (hGF : G⊆F)
    (J n M bw N : ℕ) (hnM : n≤M) (hbw : 0<bw)
    (A : ℝ) (hA : 5≤A) (Z U V W : Fin J → Set (GridSpace d))
    (hb : HasBandBuffers μ J G (physicalBandSmallRadius n M bw)
      (physicalBandLargeRadius n bw) A N Z U V W)
    (δ : ℝ) (k : NNReal) (hnk : dyadicRadius n≤(k : ℝ)) (hδ : 4*(k : ℝ)≤δ) :
    ∀ a b : ApproximationIndex E F J V (physicalBandMesh n M bw) δ k,a≠b →
      max (approximationMesh E F J V (physicalBandMesh n M bw) δ k a : ℝ)
        (approximationMesh E F J V (physicalBandMesh n M bw) δ k b : ℝ)<
      dist (approximationCentre E F J V (physicalBandMesh n M bw) δ k a)
        (approximationCentre E F J V (physicalBandMesh n M bw) δ k b) := by
  have hle (i : Fin J) : physicalBandMesh n M bw i≤k := by
    apply NNReal.coe_le_coe.mp
    exact (physicalBandMesh_upper n M bw hnM hbw i).trans hnk
  have hnear (i : Fin J) : ∀ x∈fineSites E (extendBandSets J V)
      (extendBandMesh J (physicalBandMesh n M bw)) i.val,∃ u∈F,dist x u<k := by
    intro x hx
    obtain ⟨u,hu,hxu⟩ := ((actual_physical_fine_sites d μ E F G hE hFE hGF
      J n M bw N A hA Z U V W hb) i).2.2.1 x hx
    exact ⟨u,hu,hxu.trans_le ((physicalBandLargeRadius_upper n bw i).trans hnk)⟩
  exact approximationCentre_separation E F J V (physicalBandMesh n M bw)
    (physicalBandMesh_antitone n M bw) δ k hle hδ hnear

end HarmonicMeasure.Approximation
