module

public import PalomarGeometricDefinitions
public import PalomarAnalyticStatementBridges
public import PalomarIFSStatementBridges
public import ArbitraryCompactApproximation
public import SelfSimilarSupremumIdentities
public import FullCompactReduction
public import GeometricQuantitativePrefix

@[expose] public section

set_option backward.proofsInPublic true


/-!
Self-similar approximation, its two supremum identities, reduction to compact sets and the quantitative prefix estimate.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric
open HarmonicMeasure.Potential HarmonicMeasure.SelfSimilar
open HarmonicMeasure.Approximation
open scoped ENNReal NNReal Topology
namespace PalomarHarmonic

theorem mu_measure_eq_canonical (d : ℕ) (hd : 3≤d) (K : Set (E d))
    (hK : IsCompact K) (hcap : capacity d K≠0) :
    (mu d hd K hK hcap : Measure (E d))=
      (canonicalEquilibriumProbability d hd K hK hcap : Measure (E d)) :=
  congrArg (fun π : ProbabilityMeasure (E d) => (π : Measure (E d)))
    (mu_eq_canonical d hd K hK hcap)

theorem finiteCharge_eq_canonical (d : ℕ) (hd : 3≤d) (K : Set (E d))
    (hK : IsCompact K) (hcap : capacity d K≠0) :
    finiteCharge d hd K hK hcap=canonicalCapacitaryFiniteMeasure d hd K hK := by
  apply FiniteMeasure.toMeasure_injective
  change (capacity d K).toNNReal • (mu d hd K hK hcap : Measure (E d))=
    canonicalCapacitaryMeasure d hd K hK
  rw [←Measure.coe_nnreal_smul, capacity_eq_native, ENNReal.coe_toNNReal
    (newtonianCapacityOn_ne_top d K hK (nonempty_of_newtonianCapacityOn_ne_zero d K hcap)),
    mu_measure_eq_canonical]
  exact (canonicalCapacitaryMeasure_eq_capacity_smul_probability d hd K hK hcap).symm

theorem Proofs.theorem_1_3 (d : ℕ) (hd : 3≤d) (K : Set (E d)) (hK : IsCompact K)
    (hcap : capacity d K≠0) (A : ℕ→ℝ) (hA : ∀ j,2≤A j) :
    Nonempty (ApproximationData d hd K hK hcap A) := by
  letI : NeZero d := ⟨by omega⟩
  obtain ⟨P⟩ := HarmonicMeasure.Approximation.exists_selfSimilar_approximation d hd K hK hcap A hA
  let S : ℕ→IFS d := fun j => IFS.ofNative (P.system j) (P.homotheties j)
    (nonempty_of_newtonianCapacityOn_ne_zero d _ (P.nonpolar j))
  refine ⟨{
    radius := P.radius
    radius_pos := P.radius_pos
    system := S
    two_geometry := fun j => IFS.ofNative_geometry _ _ _ _ _ P.radius_pos
      (P.half_ball j) (P.into_two j) (P.separated_two j)
    prescribed_geometry := fun j => IFS.ofNative_geometry _ _ _ _ _ P.radius_pos
      (P.half_ball j) (P.into_prescribed j) (P.separated_prescribed j)
    nonpolar := P.nonpolar
    capacity_limit := P.capacity_tendsto
    probability_limit := ?_
    charge_limit := ?_
    energy_limit := ?_
    dimension := P.dimension
    exact := ?_
    real_liminf := ?_
    ennreal_liminf := ?_
  }⟩
  · simpa only [S,IFS.ofNative,mu_eq_canonical] using P.probability_tendsto
  · simpa only [S,IFS.ofNative,finiteCharge_eq_canonical] using P.charge_tendsto
  · simpa only [S,IFS.ofNative,mu_measure_eq_canonical, energy_eq_native] using P.energy_tendsto
  · intro j
    exact ⟨by simpa only [S,IFS.ofNative,mu_measure_eq_canonical, ExactDim_iff_native] using (P.exact_dimension j).1,
      by simpa only [S,IFS.ofNative,mu_measure_eq_canonical, upperHD_eq_native] using (P.exact_dimension j).2⟩
  · simpa only [mu_measure_eq_canonical, upperHD_eq_native] using P.dimension_liminf
  · simpa only [mu_measure_eq_canonical, upperHD_eq_native] using
      P.canonical_dimension_liminf hd K hK hcap A

theorem selfSimilarValues_eq_native (d : ℕ) [NeZero d] (hd : 3≤d) (A : ℝ) (hA : 2≤A) :
    selfSimilarValues d hd A=HarmonicMeasure.Paper.separatedSelfSimilarDimensionValues d hd A := by
  ext u
  constructor
  · rintro ⟨S,R,hg,hcap,s,he,hu⟩
    let T := S.toNative R A hA hg
    have hKT : T.attractor=S.K := S.toNative_attractor R A hA hg
    have hcapT : newtonianCapacityOn d T.attractor≠0 := by rwa [hKT]
    have hm : (canonicalEquilibriumProbability d hd T.attractor T.attractor_compact hcapT : Measure (E d))=
        (mu d hd S.K S.compact hcap : Measure (E d)) := by
      apply congrArg (fun π : ProbabilityMeasure (E d) => (π : Measure (E d)))
      exact (canonicalEquilibriumProbability_eq_of_set_eq d hd _ _ _ _ _ _ hKT).trans
        (mu_eq_canonical d hd S.K S.compact hcap).symm
    refine ⟨S.card,T,R,hg.1,S.toNative_homotheties R A hA hg,?_,?_,?_,hcapT,s,?_,?_⟩
    · rw [hKT]
      exact hg.2.1
    · exact hg.2.2.1
    · exact hg.2.2.2
    · simpa only [hm, ←ExactDim_iff_native] using he
    · simpa only [hm, ←upperHD_eq_native] using hu
  · rintro ⟨N,T,R,hR,hHom,hHalf,hInto,hSep,hcap,s,he,hu⟩
    let S := IFS.ofNative T hHom (nonempty_of_newtonianCapacityOn_ne_zero d _ hcap)
    refine ⟨S,R,IFS.ofNative_geometry T hHom _ R A hR hHalf hInto hSep,hcap,s,?_,?_⟩
    · simpa only [S,IFS.ofNative,mu_measure_eq_canonical, ExactDim_iff_native] using he
    · simpa only [S,IFS.ofNative,mu_measure_eq_canonical, upperHD_eq_native] using hu

theorem Proofs.theorem_1_3_sup_any (d : ℕ) (hd : 3≤d) (A : ℝ) (hA : 2≤A) :
    dimensionSupENNReal d=sSup (selfSimilarValues d hd A) ∧
      D d=(sSup (selfSimilarValues d hd A)).toReal := by
  letI : NeZero d := ⟨by omega⟩
  have h : dimensionSupENNReal d=sSup (selfSimilarValues d hd A) := by
    rw [dimensionSupENNReal_eq_native, selfSimilarValues_eq_native d hd A hA]
    exact HarmonicMeasure.Paper.dimensionSupENNReal_eq_fixed_separation_selfSimilar_sup d hd A hA
  exact ⟨h,congrArg ENNReal.toReal h⟩

theorem Proofs.theorem_1_3_sup_two (d : ℕ) (hd : 3≤d) :
    dimensionSupENNReal d=sSup (selfSimilarValues d hd 2) ∧
      D d=(sSup (selfSimilarValues d hd 2)).toReal :=
  Proofs.theorem_1_3_sup_any d hd 2 le_rfl

theorem Proofs.lemma_2_1 (d : ℕ) (hd : 3≤d) (a : ℝ)
    (h : ∀ (K : Set (E d)) (hK : IsCompact K) (hcap : capacity d K≠0),
      (upperHD (mu d hd K hK hcap : Measure (E d))).toReal≤a) : D d≤a := by
  rw [D_eq_native]
  apply HarmonicMeasure.Paper.dimensionSup_le_of_canonical_compact_bound d hd a
  intro K hK hcap
  simpa only [mu_measure_eq_canonical, upperHD_eq_native] using h K hK hcap

theorem Proofs.lemma_4_1 (d : ℕ) (hd : 3≤d) : ∃ C : ℝ,1≤C ∧
  Tendsto (fun L : ℝ => C*(L^(-1/3 : ℝ)+L^(-((d-2 : ℕ) : ℝ)/3))) atTop (𝓝 0) ∧
  ∃ L0 : ℝ,64<L0 ∧ ∀ L : ℝ,L0≤L →
    let ε := C*(L^(-1/3 : ℝ)+L^(-((d-2 : ℕ) : ℝ)/3))
    0≤ε ∧ ε<1 ∧ ∀ (S : IFS d),Geometry S 1 L → ∀ hcap : capacity d S.K≠0,
      let μ : Measure (E d) := mu d hd S.K S.compact hcap
      (∀ w : List (Fin S.card),0<wordMass S μ w ∧ ∀ B : Set (E d),MeasurableSet B → B⊆S.K →
        (1-ε)*(μ B).toReal≤(μ (wordMap S w '' B)).toReal/wordMass S μ w ∧
        (μ (wordMap S w '' B)).toReal/wordMass S μ w≤(1+ε)*(μ B).toReal) ∧
      ∃ p : ℝ,0<p ∧ ∀ (i : Fin S.card) w,p≤wordMass S μ (i::w)/wordMass S μ w := by
  letI : NeZero d := ⟨by omega⟩
  obtain ⟨C,hC,hLimit,L0,hL0,hData⟩ :=
    HarmonicMeasure.Heat.exists_geometric_quantitative_prefix_comparison.{0} d hd
  refine ⟨C,hC,hLimit,L0,hL0,?_⟩
  intro L hL
  obtain ⟨he0,he1,hAll⟩ := hData L hL
  refine ⟨he0,he1,?_⟩
  intro S hg hcap
  have hL2 : 2≤L := by linarith
  let T := S.toNative 1 L hL2 hg
  have hKT : T.attractor=S.K := S.toNative_attractor 1 L hL2 hg
  have hcapT : newtonianCapacityOn d T.attractor≠0 := by rwa [hKT]
  have hmap (i : Fin S.card) : (T.maps i : E d→E d)=affine S i :=
    funext (S.nativeMap_apply i)
  have hInto : ∀ i,T.maps i '' closedBall (0 : E d) L⊆ball 0 1 := by
    intro i
    simpa only [hmap,mul_one] using hg.2.2.1 i
  have hSep : Pairwise (fun i j => Disjoint
      (T.maps i '' closedBall (0 : E d) L) (T.maps j '' closedBall (0 : E d) L)) := by
    simpa only [hmap,mul_one] using hg.2.2.2
  have hHalf : T.attractor⊆closedBall (0 : E d) (1/2) := by
    rw [hKT]
    exact hg.2.1.trans ball_subset_closedBall
  obtain ⟨hp,hr,p,hp0,hp1,hchild⟩ := hAll (Fin S.card) T
    (S.toNative_homotheties 1 L hL2 hg) hInto hSep hHalf hcapT
  have hm : (canonicalEquilibriumProbability d hd T.attractor T.attractor_compact hcapT : Measure (E d))=
      (mu d hd S.K S.compact hcap : Measure (E d)) := by
    apply congrArg (fun π : ProbabilityMeasure (E d) => (π : Measure (E d)))
    exact (canonicalEquilibriumProbability_eq_of_set_eq d hd _ _ _ _ _ _ hKT).trans
      (mu_eq_canonical d hd S.K S.compact hcap).symm
  have hw (w : List (Fin S.card)) : (T.wordMap w : E d→E d)=wordMap S w :=
    funext (S.toNative_wordMap 1 L hL2 hg w)
  have hc (w : List (Fin S.card)) : T.attractorCylinder w=cylinder S w := by
    simp only [SimilaritySystem.attractorCylinder,hKT,hw,cylinder]
  refine ⟨?_,p,hp0,?_⟩
  · intro w
    refine ⟨?_,?_⟩
    · simpa only [hm,hc,wordMass,measureReal_def] using hp w
    · intro B hB hBK
      have hBKT : B⊆T.attractor := by rwa [hKT]
      exact ⟨by simpa only [hm,hc,hw,wordMass,measureReal_def] using hr.lower w B hB hBKT,
        by simpa only [hm,hc,hw,wordMass,measureReal_def] using hr.upper w B hB hBKT⟩
  · intro i w
    simpa only [hm,hc,wordMass,measureReal_def] using hchild i w

end PalomarHarmonic
