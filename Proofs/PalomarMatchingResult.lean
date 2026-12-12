module

public import PalomarMatchingEventBridges

@[expose] public section

set_option backward.proofsInPublic true


noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace BigOperators
namespace PalomarHarmonic
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem actual_matching_probability (d C0 : ℕ) (hd : 3≤d)
    (K F : Set (E d)) (hK : IsCompact K) (hcap : capacity d K≠0)
    (hz : ∀ x∈K,‖x‖≤(1/4 : ℝ)) (hF : IsCompact F) (hFK : F⊆K)
    (μ : ProbabilityMeasure (E d))
    (hμ : μ=HarmonicMeasure.Potential.canonicalEquilibriumProbability d hd K hK hcap)
    (hFmass : (μ : Measure (E d)) F≠0)
    (c η : ℝ) (hc : 0<c) (hη : 0<η) (G : ℕ→Set (E d))
    (hGF : ∀ n,G n⊆F) (hC0 : 1≤C0)
    (C : CertifiedSequence d (ProbabilityTheory.cond (μ : Measure (E d)) F) K F c G C0 η) :
  ∃ tail : ℕ, ∃ δ : ℕ→ℝ, ∃ L : ℕ→NNReal,
    (∀ j,0 < δ j) ∧ Antitone δ ∧ Tendsto δ atTop (𝓝 0) ∧ Monotone L ∧
    Tendsto (fun j =>  (L j : ℝ)) atTop atTop ∧
    (∀ j,(4 : NNReal) ≤ L j ∧ 4*(coarseMesh (j+tail+C.shift) : ℝ) ≤ δ j ∧
      5 ≤ (2 : ℝ)^(bufferWeight c C.bands (j+tail+C.shift)/capacityWeightBound d)) ∧
    Tendsto (fun j =>  bufferWeight c C.bands (j+tail+C.shift)/(L j : ℝ)^(d-2)) atTop atTop ∧
    Tendsto (fun j =>  Real.log (L j : ℝ)/(j+tail+C.shift : ℕ)) atTop (𝓝 0) ∧
    ∃ T : ℕ→Set (E d), ∃ ht : ∀ j,IsCompact (T j),
    ∃ hct : ∀ j,capacity d (T j) ≠ 0,
      (∀ j,(T j).Nonempty ∧ T j⊆ball (0 : E d) (1/2) ∧
        T j=(C.stage (j+tail)).pieceUnion F (δ j) (L j) (T j)) ∧
      Tendsto (fun j =>  capacity d (T j)) atTop (𝓝 (capacity d K)) ∧
      Tendsto (fun j =>  mu d hd (T j) (ht j) (hct j)) atTop (𝓝 μ) ∧
      Tendsto (fun j =>  finiteCharge d hd (T j) (ht j) (hct j)) atTop
        (𝓝 (finiteCharge d hd K hK hcap)) ∧
      let ν := pathMixture d (sphereLaw d 2)
      ∃ j0 : ℕ,
        let A := fun j =>  (C.stage (j+j0+tail)).matchingEvent F (L (j+j0)) (T (j+j0))
        let Hn := fun j =>  hitEvent d (T (j+j0))
          ((C.stage (j+j0+tail)).fineUnion (L (j+j0)) (T (j+j0)))
        Tendsto (fun j =>  ν (hitEvent d K F\A j)+ν (Hn j\A j)) atTop (𝓝 0) ∧
        Tendsto (fun j =>  ν (A j)) atTop (𝓝 (ν (hitEvent d K F))) ∧
        Tendsto (fun j =>  ν (Hn j)) atTop (𝓝 (ν (hitEvent d K F))) := by
  subst μ
  letI : NeZero d := ⟨by omega⟩
  let Cn := C.toNative
  have hResult := Cn.exists_actual_matched_capacitary_approximation hd K F hK hcap hz
    hF hFK hFmass c η hc G hGF hC0
  rcases hResult with ⟨tail,δ,L,hA,hδ,hL,hδpos,hAnti,hδlim,hMono,hTop,hWL,hLog,
    hcapT,hCap,hProb,hCharge,j0,hMatch,hAprob,hHprob⟩
  let Q := fun j => Cn.physicalAssignment hd hK hF.measurableSet hFK hGF hC0
    (j+tail) (hA j) (δ j) (hδ j)
  let S := fun j => (Q j).system (HarmonicMeasure.Approximation.coarseMesh_le_one _) hz (L j) (hL j)
  let T := fun j => (S j).attractor
  have hL2 (j : ℕ) : (2 : NNReal)≤L j := (by norm_num : (2 : NNReal)≤4).trans (hL j)
  have hFixed (j : ℕ) : T j=(C.stage (j+tail)).pieceUnion F (δ j) (L j) (T j) := by
    rw [PhysicalCertificate.pieceUnion_eq_native _ F (δ j) (L j) (hL2 j) (T j)]
    symm
    simpa [Q,S,T,Cn,CertifiedSequence.toNative,HarmonicMeasure.Approximation.CertifiedApproximationSequence.physicalAssignment] using
      ((Cn.stage (j+tail)).physical_assignment_allPieceUnion_eq_attractor hd hK F hF.measurableSet
        hFK (hGF (j+tail+C.shift))
        (by simpa only [one_mul,Cn,CertifiedSequence.toNative] using Nat.mul_le_mul_right (j+tail+C.shift) hC0)
        (C.bandwidth_bound (j+tail+C.shift)).1 (C.admissible (j+tail)).2.2 (hA j)
        (δ j) (HarmonicMeasure.Approximation.coarseMesh (j+tail+C.shift))
        (HarmonicMeasure.Approximation.coarseMesh_ne_zero _)
        (HarmonicMeasure.Approximation.coarseMesh_le_one _)
        (HarmonicMeasure.Approximation.dyadicRadius_le_coarseMesh _) (hδ j) hz (L j) (hL j))
  have hLaw : pathMixture d (sphereLaw d 2)=HarmonicMeasure.Heat.brownianPathLaw d
      (HarmonicMeasure.Potential.translatedUniformSphereMeasure d (by omega) 0 2) := by
    rw [sphereLaw_eq_native d (by omega) 2,pathMixture_eq_native]
  have hAM (j : ℕ) : (C.stage (j+j0+tail)).matchingEvent F (L (j+j0)) (T (j+j0))=
      HarmonicMeasure.Heat.physicalMatchingEvent (Cn.stage (j+j0+tail)) F
        (L (j+j0)) (hL2 (j+j0)) (T (j+j0)) :=
    (C.stage (j+j0+tail)).matchingEvent_eq_native F (L (j+j0)) (hL2 (j+j0)) (T (j+j0))
  have hHM (j : ℕ) : hitEvent d (T (j+j0))
      ((C.stage (j+j0+tail)).fineUnion (L (j+j0)) (T (j+j0)))=
      HarmonicMeasure.Heat.brownianHitEvent d (T (j+j0))ᶜ
        (⋃ i : Fin C.bands,(Cn.stage (j+j0+tail)).finePieceUnion i
          (L (j+j0)) (hL2 (j+j0)) (T (j+j0))) := by
    rw [hitEvent_eq_native,PhysicalCertificate.fineUnion_eq_native _ _ (hL2 (j+j0))]
    rfl
  refine ⟨tail,δ,L,hδpos,hAnti,hδlim,hMono,hTop,(fun j => ⟨hL j,hδ j,hA j⟩),hWL,hLog,
    T,(fun j => (S j).attractor_compact),hcapT,?_,hCap,?_,?_,j0,?_,?_,?_⟩
  · intro j
    exact ⟨HarmonicMeasure.Potential.nonempty_of_newtonianCapacityOn_ne_zero d (T j) (hcapT j),
      (Q j).attractor_subset_halfBall (HarmonicMeasure.Approximation.coarseMesh_le_one _) hz (L j) (hL j),
      hFixed j⟩
  · simpa only [mu_eq_canonical] using hProb
  · simpa only [matchingFiniteCharge_eq_canonical] using hCharge
  · simp only [hLaw,hAM,hHM,hitEvent_eq_native]
    simpa [T,S,Q,Cn,CertifiedSequence.toNative,Nat.add_assoc] using hMatch
  · simp only [hLaw,hAM,hitEvent_eq_native]
    simpa [T,S,Q,Cn,CertifiedSequence.toNative,Nat.add_assoc] using hAprob
  · simp only [hLaw,hHM,hitEvent_eq_native]
    simpa [T,S,Q,Cn,CertifiedSequence.toNative,Nat.add_assoc] using hHprob

theorem Proofs.lemma_7_1 (d C0 : ℕ) (hd : 3 ≤ d)
    (K F : Set (E d)) (hK : IsCompact K) (hcap : capacity d K ≠ 0)
    (hz : ∀ x∈K,‖x‖ ≤ (1/4 : ℝ)) (hF : IsCompact F) (hFK : F⊆K)
    (hFmass : (mu d hd K hK hcap : Measure (E d)) F ≠ 0)
    (c η : ℝ) (hc : 0 < c) (hη : 0 < η) (G : ℕ→Set (E d))
    (hGF : ∀ n,G n⊆F) (hC0 : 1 ≤ C0)
    (C : CertifiedSequence d (ProbabilityTheory.cond (mu d hd K hK hcap : Measure (E d)) F)
      K F c G C0 η) :
  ∃ tail : ℕ, ∃ δ : ℕ→ℝ, ∃ L : ℕ→NNReal,
    (∀ j,0 < δ j) ∧ Antitone δ ∧ Tendsto δ atTop (𝓝 0) ∧ Monotone L ∧
    Tendsto (fun j =>  (L j : ℝ)) atTop atTop ∧
    (∀ j,(4 : NNReal) ≤ L j ∧ 4*(coarseMesh (j+tail+C.shift) : ℝ) ≤ δ j ∧
      5 ≤ (2 : ℝ)^(bufferWeight c C.bands (j+tail+C.shift)/capacityWeightBound d)) ∧
    Tendsto (fun j =>  bufferWeight c C.bands (j+tail+C.shift)/(L j : ℝ)^(d-2)) atTop atTop ∧
    Tendsto (fun j =>  Real.log (L j : ℝ)/(j+tail+C.shift : ℕ)) atTop (𝓝 0) ∧
    ∃ T : ℕ→Set (E d), ∃ ht : ∀ j,IsCompact (T j),
    ∃ hct : ∀ j,capacity d (T j) ≠ 0,
      (∀ j,(T j).Nonempty ∧ T j⊆ball (0 : E d) (1/2) ∧
        T j=(C.stage (j+tail)).pieceUnion F (δ j) (L j) (T j)) ∧
      Tendsto (fun j =>  capacity d (T j)) atTop (𝓝 (capacity d K)) ∧
      Tendsto (fun j =>  mu d hd (T j) (ht j) (hct j)) atTop (𝓝 (mu d hd K hK hcap)) ∧
      Tendsto (fun j =>  finiteCharge d hd (T j) (ht j) (hct j)) atTop
        (𝓝 (finiteCharge d hd K hK hcap)) ∧
      let ν := pathMixture d (sphereLaw d 2)
      ∃ j0 : ℕ,
        let A := fun j =>  (C.stage (j+j0+tail)).matchingEvent F (L (j+j0)) (T (j+j0))
        let Hn := fun j =>  hitEvent d (T (j+j0))
          ((C.stage (j+j0+tail)).fineUnion (L (j+j0)) (T (j+j0)))
        Tendsto (fun j =>  ν (hitEvent d K F\A j)+ν (Hn j\A j)) atTop (𝓝 0) ∧
        Tendsto (fun j =>  ν (A j)) atTop (𝓝 (ν (hitEvent d K F))) ∧
        Tendsto (fun j =>  ν (Hn j)) atTop (𝓝 (ν (hitEvent d K F))) := by
  exact actual_matching_probability d C0 hd K F hK hcap hz hF hFK
    (mu d hd K hK hcap) (mu_eq_canonical d hd K hK hcap) hFmass c η hc hη G hGF hC0 C


end PalomarHarmonic
