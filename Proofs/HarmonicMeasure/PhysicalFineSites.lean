module

public import HarmonicMeasure.CapacityBufferSequence
public import HarmonicMeasure.FiniteFineAvailability

@[expose] public section


/-! Actual fine centres for the physical capacity buffers. Compactness gives
finite staged maximal nets; retained classes are covered and every fine
centre is close to F. Within-band and cross-band separations are literal. -/
noncomputable section
open Filter Set Function MeasureTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation

def physicalBandMesh {J : ℕ} (n M bw : ℕ) (i : Fin J) : NNReal :=
  ⟨physicalBandSmallRadius n M bw i,(dyadicRadius_pos _).le⟩

@[simp] theorem coe_physicalBandMesh {J : ℕ} (n M bw : ℕ) (i : Fin J) :
    (physicalBandMesh n M bw i : ℝ)=physicalBandSmallRadius n M bw i := rfl

 theorem physicalBandMesh_ne_zero {J : ℕ} (n M bw : ℕ) (i : Fin J) :
    physicalBandMesh n M bw i≠0 := by
  have hp : (0 : ℝ)<(physicalBandMesh n M bw i : ℝ) := dyadicRadius_pos _
  exact_mod_cast hp.ne'

 theorem actual_physical_fine_sites (d : ℕ) (μ : Measure (GridSpace d))
    (E F G : Set (GridSpace d)) (hE : IsCompact E) (hFE : F⊆E) (hGF : G⊆F)
    (J n M bw N : ℕ) (A : ℝ) (hA : 5≤A) (Z U V W : Fin J → Set (GridSpace d))
    (hb : HasBandBuffers μ J G (physicalBandSmallRadius n M bw)
      (physicalBandLargeRadius n bw) A N Z U V W) :
    let Vnat := extendBandSets J V
    let hnat := extendBandMesh J (physicalBandMesh n M bw)
    ∀ i : Fin J,(fineSites E Vnat hnat i.val).Finite ∧
      (∀ x,x∈leastCoverClass J (bufferTrim J F U W) U i →
        ∃ z∈fineSites E Vnat hnat i.val,dist x z≤physicalBandSmallRadius n M bw i) ∧
      (∀ z,z∈fineSites E Vnat hnat i.val →
        ∃ y∈F,dist z y<physicalBandLargeRadius n bw i) ∧
      (fineSites E Vnat hnat i.val).Pairwise
        (fun x y => physicalBandSmallRadius n M bw i<dist x y) ∧
      ∀ j : Fin J,j < i → ∀ x∈fineSites E Vnat hnat i.val,
        ∀ y∈fineSites E Vnat hnat j.val,3*physicalBandSmallRadius n M bw j<dist x y := by
  intro Vnat hnat i
  rcases hb with ⟨hZ,hdisj,hunion,hb⟩
  have hh : ∀ k,hnat k≠0 := extendBandMesh_ne_zero J _ (physicalBandMesh_ne_zero n M bw)
  have hUV (k : Fin J) : U k⊆V k := (hb k).2.2.2.2.1
  have hVW (k : Fin J) : V k⊆W k := (hb k).2.2.2.2.2.1
  have hbuffer (k : Fin J) : ∀ z∈V k,∀ y,y∉W k →
      (A-1)*(physicalBandMesh n M bw k : ℝ)≤dist y z := by
    obtain ⟨_,_,_,_,_,_,_,_,hbuf⟩ := hb k
    exact hbuf
  refine ⟨fineSites_finite E hE.totallyBounded Vnat hnat hh i.val,?_,?_,?_,?_⟩
  · intro x hx
    exact fineSites_cover_bufferTrim_classes J E hE.totallyBounded F hFE U V W hUV hVW
      (physicalBandMesh n M bw) (physicalBandMesh_ne_zero n M bw) A hA hbuffer i x hx
  · intro z hz
    have hVball : Vnat i.val⊆⋃ y : Z i,Metric.ball (y : GridSpace d) (physicalBandLargeRadius n bw i) := by
      dsimp only [Vnat]
      rw [extendBandSets,dite_eq_left i.isLt]
      intro y hy
      exact ((hb i).2.2.2.2.2.2.1) (hVW i hy)
    obtain ⟨y,hy,hdist⟩ := fineSites_near_buffer_centres E (Z i) Vnat hnat i.val _ hVball z hz
    exact ⟨y,hGF ((hZ i).2 hy),hdist⟩
  · simpa only [hnat,extendBandMesh,dite_eq_left i.isLt,coe_physicalBandMesh] using
      fineSites_separated E Vnat hnat i.val
  · intro j hji x hx y hy
    have hdist := fineSites_cross_separation E Vnat hnat hji hx hy
    simpa only [hnat,extendBandMesh,dite_eq_left j.isLt,coe_physicalBandMesh] using hdist

end HarmonicMeasure.Approximation
