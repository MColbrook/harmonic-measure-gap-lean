module

public import HarmonicMeasure.CertifiedBandInputs
public import HarmonicMeasure.TrimmedPieceBandCrossing
public import HarmonicMeasure.AffineSystems

@[expose] public section


/-! Genuine finite fine-site targets at a retained physical band. The source
cover, meshes, separation, affine ratios and image-radius estimates are
proved from the certificate, maximal sites and fixed half-ball base set. -/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Approximation
open scoped ENNReal NNReal Topology BigOperators Classical
namespace HarmonicMeasure.Approximation
namespace PhysicalCapacityCertificate
variable {d n M bw J N : ℕ} {μ : Measure (GridSpace d)}
  {E G : Set (GridSpace d)} {w : ℝ}

def finePieceUnion (C : PhysicalCapacityCertificate d μ E G n M bw J N w)
    (i : Fin J) (L : NNReal) (hL : (2 : NNReal) ≤ L) (K : Set (GridSpace d)) :
    Set (GridSpace d) :=
  ⋃ v : fineSites E (extendBandSets J C.middle)
      (extendBandMesh J (physicalBandMesh n M bw)) i.val,
    affineDilation (v : GridSpace d) (physicalBandMesh n M bw i/L)
      (div_ne_zero (physicalBandMesh_ne_zero n M bw i)
        (ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : NNReal) < 2) hL))) '' K

end PhysicalCapacityCertificate
end HarmonicMeasure.Approximation
namespace HarmonicMeasure.Heat
open MarkovProcess

theorem brownian_certified_fine_band_survival
    {d n M bw J N : ℕ} {μ : Measure (GridSpace d)}
    {E G : Set (GridSpace d)} {w : ℝ}
    (C : PhysicalCapacityCertificate d μ E G n M bw J N w)
    (hd : 3 ≤ d) (hE : IsCompact E) (hDw : capacityWeightBound d ≤ w)
    (hA : 5 ≤ (2 : ℝ)^(w/capacityWeightBound d))
    (F : Set (GridSpace d)) (i : Fin J) (y : GridSpace d) (z : C.classes i)
    (hy : y∈leastCoverClass J (bufferTrim J F C.inner C.outer) C.inner i)
    (hyBall : y∈Metric.ball (z : GridSpace d) ((C.radii i).radius z (C.radii i).triple))
    (L : NNReal) (hL : (2 : NNReal) ≤ L)
    (K : Set (GridSpace d)) (hK : IsCompact K)
    (hKball : K⊆Metric.closedBall 0 (1/2 : ℝ))
    (β : ProbabilityMeasure (GridSpace d)) (hβK : (β : Measure (GridSpace d)) Kᶜ=0)
    (B : NNReal) (hβE : rieszEnergy (d-2) (β : Measure (GridSpace d)) ≤ (B : ENNReal)) :
    (brownianMotionE y {ω | ContinuousPath.exitTime
      (Metric.ball (z : GridSpace d) ((C.radii i).radius z ((C.radii i).triple+1)/2)) ω <
      ContinuousPath.exitTime (C.finePieceUnion i L hL K)ᶜ ω}).toReal ≤
      Real.exp (-(dyadicPieceCrossingConstant d B/(L : ℝ)^(d-2))*
        ((w-12*capacityWeightBound d)/2)) := by
  letI : NeZero d := ⟨by omega⟩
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
  let a := (C.radii i).selectedLevel z ((C.radii i).triple+1)
  let b := (C.radii i).selectedLevel z (C.radii i).triple
  have hInputs := C.trimmed_band_inputs hd hE hDw hA F i y z hy hyBall
  have hTotal : ENNReal.ofReal w ≤ ∑ j∈Finset.Icc a b,
      normalizedCapacityTerm d E (z : GridSpace d) 1 j := hInputs.1
  have hCover : ∀ j∈Finset.Icc (a+6) (b-6),
      ∀ x∈E∩Metric.closedBall (z : GridSpace d) (dyadicRadius j),
        ∃ v : sites,dist x (v : GridSpace d) ≤ (h : ℝ) := by
    intro j hj x hx
    obtain ⟨v,hv,hdist⟩ := hInputs.2.1 j hj x hx
    exact ⟨⟨v,hv⟩,hdist⟩
  have hsep : ∀ u v : sites,u≠v → (h : ℝ) ≤ dist (u : GridSpace d) (v : GridSpace d) := by
    intro u v huv
    have hb := fineSites_separated E V hnat i.val u.property v.property
      (fun heq => huv (Subtype.ext heq))
    have hb' : (h : ℝ) < dist (u : GridSpace d) (v : GridSpace d) := by
      simpa only [hnat,h,extendBandMesh,dite_eq_left i.isLt] using hb
    exact hb'.le
  have hImage : ∀ v : sites,∀ x∈K,dist (f v x) (v : GridSpace d) ≤
      (h : ℝ)/(2*(L : ℝ)) := by
    intro v x hx
    have hb := affineDilation_ball_bound (v : GridSpace d) (h/L)
      (div_ne_zero hh hLne) (hKball hx)
    simpa only [f,NNReal.coe_div,div_div,mul_comm (L : ℝ) 2] using hb
  have hw : 0 ≤ w := (capacityWeightBound_pos d hd).le.trans hDw
  have hx : y∈Metric.ball (z : GridSpace d) (dyadicRadius b) := by
    simpa only [b,←CapacityRadiusCertificate.radius_eq_dyadic_selectedLevel] using hyBall
  have hBound := brownian_trimmed_piece_band_crossing d hd E K hE hK z a b w hw hTotal
    (fun v : sites => (v : GridSpace d)) h hh hCover L hL f
    (fun v => affineDilation_ratio (v : GridSpace d) (h/L) (div_ne_zero hh hLne)) hsep hImage β hβK B hβE
    hInputs.2.2 y hx
  simpa only [a,←CapacityRadiusCertificate.radius_eq_dyadic_selectedLevel,
    PhysicalCapacityCertificate.finePieceUnion,f,sites,V,hnat,h] using hBound

end HarmonicMeasure.Heat
