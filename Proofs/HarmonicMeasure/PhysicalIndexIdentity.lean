module

public import HarmonicMeasure.PhysicalNearestAssignment

@[expose] public section


/-! The global finite reindexing retains the literal physical fine/coarse
centres and meshes. No physical centre labels are replaced by abstract
witnesses. The cohort-nearest cell definition remains in the constructor. -/
noncomputable section
open Filter Set Function MeasureTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation

set_option backward.isDefEq.respectTransparency false in
theorem physicalNearestAssignment_index_identity
    (d : ℕ) (σ : Measure (GridSpace d))
    (E F G : Set (GridSpace d)) (hE : IsCompact E) (hF : MeasurableSet F)
    (hFE : F⊆E) (hGF : G⊆F)
    (J n M bw N : ℕ) (hnM : n ≤ M) (hbw : 0 < bw)
    (A : ℝ) (hA : 5 ≤ A) (Z U V W : Fin J → Set (GridSpace d))
    (hb : HasBandBuffers σ J G (physicalBandSmallRadius n M bw)
      (physicalBandLargeRadius n bw) A N Z U V W)
    (δ : ℝ) (k : NNReal) (hnk : dyadicRadius n ≤ (k : ℝ)) (hδ : 4*(k : ℝ) ≤ δ) :
    let h := physicalBandMesh (J := J) n M bw
    let Fn := bufferTrim J F U W
    let Q := physicalNearestAssignment d σ E F G hE hF hFE hGF
      J n M bw N hnM hbw A hA Z U V W hb δ k hnk hδ
    ∃ e : Fin Q.card ≃ ApproximationIndex E F J V h δ k,∀ a,
      Q.centre a=approximationCentre E F J V h δ k (e a) ∧
      Q.mesh a=approximationMesh E F J V h δ k (e a) := by
  intro h Fn Q
  have hkpos : (0 : ℝ) < k := (dyadicRadius_pos n).trans_le hnk
  have hk : k≠0 := by exact_mod_cast hkpos.ne'
  letI (i : Fin J) : Fintype {x : GridSpace d // x∈fineSites E (extendBandSets J V)
      (extendBandMesh J h) i.val} :=
    (fineSites_finite E hE.totallyBounded (extendBandSets J V) (extendBandMesh J h)
      (extendBandMesh_ne_zero J h (physicalBandMesh_ne_zero n M bw)) i.val).fintype
  letI : Fintype (CoarseSiteIndex E F δ k) :=
    (coarseSites_finite E F hE.totallyBounded δ k hk).fintype
  let I := ApproximationIndex E F J V h δ k
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  exact ⟨e,fun _ => ⟨rfl,rfl⟩⟩

end HarmonicMeasure.Approximation
