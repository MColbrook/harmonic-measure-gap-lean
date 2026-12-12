module

public import PalomarMatchingBridges

@[expose] public section

set_option backward.proofsInPublic true


noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace BigOperators
namespace PalomarHarmonic
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

theorem matchingFiniteCharge_eq_canonical (d : ℕ) (hd : 3≤d) (K : Set (E d))
    (hK : IsCompact K) (hcap : capacity d K≠0) :
    finiteCharge d hd K hK hcap=
      HarmonicMeasure.Potential.canonicalCapacitaryFiniteMeasure d hd K hK := by
  apply FiniteMeasure.toMeasure_injective
  change ((capacity d K).toNNReal : ENNReal) • (mu d hd K hK hcap : Measure (E d))=_
  have hfin : capacity d K ≠ ⊤ := HarmonicMeasure.Potential.newtonianCapacityOn_ne_top d K hK
    (HarmonicMeasure.Potential.nonempty_of_newtonianCapacityOn_ne_zero d K hcap)
  rw [ENNReal.coe_toNNReal hfin]
  exact charge_eq_canonical d hd K hK hcap

theorem sphereLaw_eq_native (d : ℕ) (hd : 1≤d) (R : ℝ) :
    sphereLaw d R=HarmonicMeasure.Potential.translatedUniformSphereMeasure d hd 0 R := by
  rw [HarmonicMeasure.Potential.translatedUniformSphereMeasure_eq_map]
  simp only [zero_add,Measure.map_id']
  rfl

theorem pathMixture_eq_native (d : ℕ) (σ : Measure (E d)) :
    pathMixture d σ=HarmonicMeasure.Heat.brownianPathLaw d σ := rfl

theorem hitEvent_eq_native (d : ℕ) (K B : Set (E d)) :
    hitEvent d K B=HarmonicMeasure.Heat.brownianHitEvent d Kᶜ B := rfl

theorem PhysicalCertificate.fine_eq_native {d n M b J N} {σ : Measure (E d)} {K G} {w}
    (C : PhysicalCertificate d σ K G n M b J N w) (i : Fin J) :
    C.fine i=HarmonicMeasure.Approximation.fineSites K
      (HarmonicMeasure.Approximation.extendBandSets J C.toNative.middle)
      (HarmonicMeasure.Approximation.extendBandMesh J
        (HarmonicMeasure.Approximation.physicalBandMesh n M b)) i.val := by
  exact fineSites_eq_native _ _ _ _

theorem PhysicalCertificate.fineUnion_eq_native {d n M b J N} {σ : Measure (E d)} {K G} {w}
    (C : PhysicalCertificate d σ K G n M b J N w) (L : NNReal) (hL : (2 : NNReal)≤L)
    (T : Set (E d)) : C.fineUnion L T=⋃ i : Fin J,C.toNative.finePieceUnion i L hL T := by
  ext x
  simp only [PhysicalCertificate.fineUnion,Set.mem_iUnion,Set.mem_image,
    HarmonicMeasure.Approximation.PhysicalCapacityCertificate.finePieceUnion]
  simp only [Set.mem_iUnion,Set.mem_image,HarmonicMeasure.Approximation.affineDilation_apply]
  constructor
  · rintro ⟨i,z,hz,y,hy,hxy⟩
    exact ⟨i,⟨z,(C.fine_eq_native i) ▸ hz⟩,y,hy,hxy⟩
  · rintro ⟨i,z,y,hy,hxy⟩
    exact ⟨i,z,(C.fine_eq_native i).symm ▸ z.property,y,hy,hxy⟩

theorem PhysicalCertificate.pieceUnion_eq_native {d n M b J N} {σ : Measure (E d)} {K G} {w}
    (C : PhysicalCertificate d σ K G n M b J N w) (F : Set (E d)) (δ : ℝ)
    (L : NNReal) (hL : (2 : NNReal)≤L) (T : Set (E d)) :
    C.pieceUnion F δ L T=C.toNative.allPieceUnion F δ
      (HarmonicMeasure.Approximation.coarseMesh n)
      (HarmonicMeasure.Approximation.coarseMesh_ne_zero n) L hL T := by
  rw [PhysicalCertificate.pieceUnion,HarmonicMeasure.Approximation.PhysicalCapacityCertificate.allPieceUnion,
    C.fineUnion_eq_native L hL T]
  congr 1
  ext x
  simp only [Set.mem_iUnion,Set.mem_image,HarmonicMeasure.Approximation.affineDilation_apply]
  constructor
  · rintro ⟨z,hz,y,hy,hxy⟩
    exact ⟨⟨z,hz⟩,y,hy,hxy⟩
  · rintro ⟨z,y,hy,hxy⟩
    exact ⟨z,z.property,y,hy,hxy⟩

theorem PhysicalCertificate.matchingEvent_eq_native {d n M b J N} {σ : Measure (E d)} {K G} {w}
    (C : PhysicalCertificate d σ K G n M b J N w) (F : Set (E d))
    (L : NNReal) (hL : (2 : NNReal)≤L) (T : Set (E d)) :
    C.matchingEvent F L T=HarmonicMeasure.Heat.physicalMatchingEvent C.toNative F L hL T := by
  ext path
  simp only [PhysicalCertificate.matchingEvent,HarmonicMeasure.Heat.physicalMatchingEvent,
    Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_iUnion,HarmonicMeasure.Heat.fineClassMatchEvent]
  constructor
  · rintro ⟨hs,hF,ht,i,z,hz,hLand,hDist⟩
    refine ⟨⟨hs,hF⟩,i,hs,ht,⟨z,(C.fine_eq_native i) ▸ hz⟩,?_,hDist⟩
    exact hLand
  · rintro ⟨⟨hs,hF⟩,i,_hs,ht,z,hLand,hDist⟩
    exact ⟨hs,hF,ht,i,z,(C.fine_eq_native i).symm ▸ z.property,hLand,hDist⟩

end PalomarHarmonic
