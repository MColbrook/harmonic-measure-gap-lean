module

public import HarmonicMeasure.CertifiedFineCrossing

@[expose] public section


/-! The actual finite fine-piece union is compact, stays in its selected
outer buffer, and every one of its points lies inside twice a selected
middle radius. This links fine-piece landing points to the reverse bound. -/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Approximation
open scoped ENNReal NNReal Topology BigOperators Classical
namespace HarmonicMeasure.Approximation
namespace PhysicalCapacityCertificate
variable {d n M bw J N : ℕ} {μ : Measure (GridSpace d)}
  {E G : Set (GridSpace d)} {w : ℝ}

theorem finePieceUnion_properties
    (C : PhysicalCapacityCertificate d μ E G n M bw J N w)
    (hd : 3 ≤ d) (hE : IsCompact E) (hDw : capacityWeightBound d ≤ w)
    (hA : 5 ≤ (2 : ℝ)^(w/capacityWeightBound d))
    (i : Fin J) (L : NNReal) (hL : (2 : NNReal) ≤ L)
    (K : Set (GridSpace d)) (hK : IsCompact K)
    (hKball : K⊆Metric.closedBall 0 (1/2 : ℝ)) :
    IsCompact (C.finePieceUnion i L hL K) ∧
      C.finePieceUnion i L hL K⊆C.outer i ∧
      ∀ x∈C.finePieceUnion i L hL K,∃ z : C.classes i,
        x∈Metric.ball (z : GridSpace d) (2*(C.radii i).radius z ((C.radii i).triple+1)) := by
  let V := extendBandSets J C.middle
  let hnat := extendBandMesh J (physicalBandMesh n M bw)
  let sites := fineSites E V hnat i.val
  have hFinite : sites.Finite := fineSites_finite E hE.totallyBounded V hnat
    (extendBandMesh_ne_zero J _ (physicalBandMesh_ne_zero n M bw)) i.val
  letI : Fintype sites := hFinite.fintype
  let h := physicalBandMesh n M bw i
  have hh : h≠0 := physicalBandMesh_ne_zero n M bw i
  have hLne : L≠0 := ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : NNReal) < 2) hL)
  let f (v : sites) := affineDilation (v : GridSpace d) (h/L) (div_ne_zero hh hLne)
  have hUnion : C.finePieceUnion i L hL K=(⋃ v : sites,f v '' K) := rfl
  have hCentre (v : sites) : (v : GridSpace d)∈C.middle i := by
    have hb := (fineSites_subset_available E V hnat i.val v.property).1.2
    simpa only [V,extendBandSets,dite_eq_left i.isLt] using hb
  have hOffset (v : sites) (u : GridSpace d) (hu : u∈K) :
      dist (f v u) (v : GridSpace d) ≤ (h : ℝ) := by
    have hb := affineDilation_ball_bound (v : GridSpace d) (h/L)
      (div_ne_zero hh hLne) (hKball hu)
    have hb' : dist (f v u) (v : GridSpace d) ≤ (h : ℝ)/(2*(L : ℝ)) := by
      simpa only [f,NNReal.coe_div,div_div,mul_comm (L : ℝ) 2] using hb
    have hLreal : (2 : ℝ) ≤ L := by exact_mod_cast hL
    apply hb'.trans
    apply (div_le_iff₀ (by linarith only [hLreal] : (0 : ℝ) < 2*(L : ℝ))).mpr
    nlinarith only [hLreal,h.coe_nonneg]
  have hBuf := (C.hasBandBuffers hd hDw).2.2.2 i
  obtain ⟨_,_,_,_,_,_,_,_,hBuffer⟩ := hBuf
  refine ⟨?_,?_,?_⟩
  · rw [hUnion]
    exact isCompact_iUnion (fun v => hK.image (Dilation.lipschitzWith (f := f v)).continuous)
  · intro x hx
    rw [hUnion] at hx
    obtain ⟨v,u,hu,rfl⟩ := mem_iUnion.mp hx
    by_contra hNot
    have hb := hBuffer v (hCentre v) (f v u) hNot
    have ho := hOffset v u hu
    have hp : (0 : ℝ) < h := dyadicRadius_pos _
    have hFour : (4 : ℝ) ≤ (2 : ℝ)^(w/capacityWeightBound d)-1 := by linarith only [hA]
    have hMul := mul_le_mul_of_nonneg_right hFour hp.le
    change ((2 : ℝ)^(w/capacityWeightBound d)-1)*(h : ℝ) ≤ _ at hb
    linarith only [hb,ho,hMul,hp]
  · intro x hx
    rw [hUnion] at hx
    obtain ⟨v,u,hu,rfl⟩ := mem_iUnion.mp hx
    have hv := hCentre v
    obtain ⟨z,hz⟩ := mem_iUnion.mp hv
    refine ⟨z,Metric.mem_ball.mpr ?_⟩
    have hMesh := C.radius_ge_physical_small i z ((C.radii i).triple+1)
    have ho := (hOffset v u hu).trans hMesh
    have hz' := Metric.mem_ball.mp hz
    have ht := dist_triangle (f v u) (v : GridSpace d) (z : GridSpace d)
    linarith only [ho,hz',ht]

end PhysicalCapacityCertificate
end HarmonicMeasure.Approximation
