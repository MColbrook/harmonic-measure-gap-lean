module

public import PalomarCoreResults
public import PalomarGeometricResultProofs
public import PalomarScalarResults
public import PalomarMarkResults
public import PalomarAnalyticResults
public import PalomarScalarNumeratorResult
public import PalomarMatchingResult

@[expose] public section

set_option backward.proofsInPublic true


/-!
# Proofs of the numbered results

Matthew J. Colbrook and Siavash Sadeghi

The numbering follows *A dimension-independent gap for harmonic measure*.
The imported modules construct the Brownian and equilibrium measures and prove the
analytic, scalar and approximation results. The declarations below give these
proofs in the notation of `Challenge`.
-/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace BigOperators
namespace PalomarHarmonic

theorem theorem_1_1 (d : ℕ) (hd : 3 ≤ d) : D d ≤ (d : ℝ)-2/3 := by
  exact Proofs.theorem_1_1 d hd

theorem theorem_1_2 : D 3 < 102/49 ∧ ∀ d : ℕ,4 ≤ d →
  let m := (d-1 : ℕ); let a := Real.exp (-2); let t := positiveRoot (m : ℝ) a
  D d < (d : ℝ)-1+a ∧ 0 < t ∧ t < 1 ∧ quadraticCoefficient (m : ℝ) a*t^2+t-a=0 ∧
    D d ≤ (d : ℝ)-2+(1-t)⁻¹ := by
  exact Proofs.theorem_1_2

theorem theorem_1_3 (d : ℕ) (hd : 3 ≤ d) (K : Set (E d)) (hK : IsCompact K)
    (hcap : capacity d K ≠ 0) (A : ℕ→ℝ) (hA : ∀ j,2 ≤ A j) :
    Nonempty (ApproximationData d hd K hK hcap A) := by
  exact Proofs.theorem_1_3 d hd K hK hcap A hA

theorem theorem_1_3_sup_two (d : ℕ) (hd : 3 ≤ d) :
  dimensionSupENNReal d=sSup (selfSimilarValues d hd 2) ∧
    D d=(sSup (selfSimilarValues d hd 2)).toReal := by
  exact Proofs.theorem_1_3_sup_two d hd

theorem theorem_1_3_sup_any (d : ℕ) (hd : 3 ≤ d) (A : ℝ) (hA : 2 ≤ A) :
  dimensionSupENNReal d=sSup (selfSimilarValues d hd A) ∧
    D d=(sSup (selfSimilarValues d hd A)).toReal := by
  exact Proofs.theorem_1_3_sup_any d hd A hA

theorem lemma_2_1 (d : ℕ) (hd : 3 ≤ d) (a : ℝ)
    (h : ∀ (K : Set (E d)) (hK : IsCompact K) (hcap : capacity d K ≠ 0),
      (upperHD (mu d hd K hK hcap : Measure (E d))).toReal ≤ a) : D d ≤ a := by
  exact Proofs.lemma_2_1 d hd a h

theorem lemma_2_2 (d : ℕ) (hd : 3 ≤ d) (K : Set (E d)) (hK : IsCompact K)
    (hcap : capacity d K ≠ 0) :
  let μ := charge d hd K hK hcap
  ∀ (F : Set (E d)), IsCompact F → F⊆K → 0 < μ F → ∀ s : ℝ,(d : ℝ)-1 < s → s < (d : ℝ) →
  (∀ y∈F,potential d μ y=1) →
  (∀ y∈F,∃ C r : ℝ,0 ≤ C ∧ 0 < r ∧ ∀ a : ℝ,0 < a → a < r → μ (ball y a) ≤ ENNReal.ofReal (C*a^s)) →
  ∀ ψ : E d→ℝ, Test ψ → (∀ y∈F,∀ᶠ x in 𝓝 y,ψ x=1) →
  ∀ (U : Set (E d)) (ε : ℝ), tsupport ψ⊆U → (μ (closure U\F)).toReal ≤ ε →
  ∀ η : ℝ,0 < η → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
    (s-(d : ℝ)+2)*(μ F).toReal-η ≤ (∫ x,ψ x*W (vacancy d μ (ρ^2)) x)/ell ρ ∧
    (s-(d : ℝ)+1)*(μ F).toReal-ε-η ≤ (∫ x,ψ x*Hnn (vacancy d μ (ρ^2)) x)/ell ρ ∧
    (∫ x,ψ x*density d μ (ρ^2) x*Real.log (density d μ (ρ^2) x))/ell ρ ≤ 
      ((d : ℝ)-s)*(μ F).toReal+(d : ℝ)*ε+η := by
  exact Proofs.lemma_2_2 d hd K hK hcap

theorem lemma_3_1 (d : ℕ) (hd : 3 ≤ d) (K : Set (E d)) (hK : IsCompact K)
    (hcap : capacity d K ≠ 0) (ψ : E d→ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hcψ : HasCompactSupport ψ) (hψn : ∀ x,0 ≤ ψ x) :
  let μ := charge d hd K hK hcap
  ∃ R : ℝ→ℝ, Tendsto (fun ρ =>  R ρ/ell ρ) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    ∀ ρ : ℝ,0 < ρ → 0 ≤ R ρ ∧
      (1/2 : ℝ)*(∫ x,ψ x*W (vacancy d μ (ρ^2)) x) ≤ 
        (∫ x,ψ x*density d μ (ρ^2) x*Real.log (density d μ (ρ^2) x))+R ρ := by
  exact Proofs.lemma_3_1 d hd K hK hcap ψ hψ hcψ hψn

theorem proposition_3_2 (d : ℕ) (hd : 3 ≤ d) (u : ℝ) (hu : 0 < u) (hu1 : u < 1) :
  let m := (d-1 : ℕ); let A := (1+u/(m : ℝ))^m
  let C := ((m : ℝ)+1)/(m : ℝ)*(A-1); let θ := (1-u)*A
  D d ≤ (d : ℝ)-(C+θ)/(1+C+θ/2) ∧ D 3 ≤ 25/11 := by
  exact Proofs.proposition_3_2 d hd u hu hu1

theorem lemma_4_1 (d : ℕ) (hd : 3 ≤ d) : ∃ C : ℝ,1 ≤ C ∧
  Tendsto (fun L : ℝ =>  C*(L^(-1/3 : ℝ)+L^(-((d-2 : ℕ) : ℝ)/3))) atTop (𝓝 0) ∧
  ∃ L0 : ℝ,64 < L0 ∧ ∀ L : ℝ,L0 ≤ L →
    let ε := C*(L^(-1/3 : ℝ)+L^(-((d-2 : ℕ) : ℝ)/3))
    0 ≤ ε ∧ ε < 1 ∧ ∀ (S : IFS d),Geometry S 1 L → ∀ hcap : capacity d S.K ≠ 0,
      let μ : Measure (E d) := mu d hd S.K S.compact hcap
      (∀ w : List (Fin S.card),0 < wordMass S μ w ∧ ∀ B : Set (E d),MeasurableSet B → B⊆S.K →
        (1-ε)*(μ B).toReal ≤ (μ (wordMap S w '' B)).toReal/wordMass S μ w ∧
        (μ (wordMap S w '' B)).toReal/wordMass S μ w ≤ (1+ε)*(μ B).toReal) ∧
      ∃ p : ℝ,0 < p ∧ ∀ (i : Fin S.card) w,p ≤ wordMass S μ (i::w)/wordMass S μ w := by
  exact Proofs.lemma_4_1 d hd

theorem lemma_4_2 (d : ℕ) (hd : 3 ≤ d) (S : IFS d) (hg : Geometry S 1 2)
    (hcap : capacity d S.K ≠ 0) (s : NNReal)
    (he : ExactDim (mu d hd S.K S.compact hcap : Measure (E d)) s) (hs : (d : ℝ)-1 < (s : ℝ))
    (ψ : E d→ℝ) (hψ : Test ψ) (hone : ∀ y∈S.K,∀ᶠ x in 𝓝 y,ψ x=1) :
  let μ : Measure (E d) := mu d hd S.K S.compact hcap
  Tendsto (fun ρ : ℝ =>  (∫ x,ψ x*W (probabilityVacancy d μ (ρ^2)) x)/ell ρ)
    (𝓝[>] (0 : ℝ)) (𝓝 ((s : ℝ)-(d : ℝ)+2)) ∧
  (∀ ε : ℝ,0 < ε → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
    (s : ℝ)-(d : ℝ)+1-ε ≤ (∫ x,ψ x*Hnn (probabilityVacancy d μ (ρ^2)) x)/ell ρ) := by
  exact Proofs.lemma_4_2 d hd S hg hcap s he hs ψ hψ hone

theorem lemma_4_3 (d : ℕ) (hd : 3 ≤ d) (S : IFS d) (hg : Geometry S 1 2)
    (hcap : capacity d S.K ≠ 0) :
  let μ : Measure (E d) := mu d hd S.K S.compact hcap
  (∀ ψ : E d→ℝ,Measurable ψ → (∀ x,0 ≤ ψ x ∧ ψ x ≤ 1) → HasCompactSupport ψ →
    Tendsto (fun β : ℝ =>  limsup (badEnergyRatio S μ ψ β) (𝓝[>] (0 : ℝ)))
      (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
  (∀ β : ℝ,0 < β → ∃ L κ c : ℝ,0 ≤ L ∧ 0 < κ ∧ κ ≤ 1 ∧ 0 < c ∧
    ∀ ρ : ℝ,0 < ρ → ∀ (w : List (Fin S.card)) (x : E d),
    x∈goodRegion S μ ρ β → x∈wordMap S w '' annulus S →
      let v := probabilityVacancy d μ (ρ^2)
      ‖H v x‖ ≤ L*W v x ∧ ‖H v x‖/W v x ≤ L ∧ c ≤ wordRatio S w*‖gradient v x‖/v x ∧
        ContactRadius v x (wordRatio S w*κ) ∧ wordRatio S w*κ ≤ 1) := by
  exact Proofs.lemma_4_3 d hd S hg hcap

theorem proposition_5_1 (d : ℕ) (hd : 3 ≤ d) (S : IFS d) (hg : Geometry S 1 2)
    (hcap : capacity d S.K ≠ 0) (s : NNReal)
    (he : ExactDim (mu d hd S.K S.compact hcap : Measure (E d)) s) (hs : (d : ℝ)-1 < (s : ℝ))
    (ψ : E d→ℝ) (hψ : Test ψ) (hone : ∀ y∈closedBall (0 : E d) 1,∀ᶠ x in 𝓝 y,ψ x=1)
    (G B : ℝ→ℝ) (hG : IsWeight G) (hB : Measurable B) (C : ℝ) (hC : 0 ≤ C)
    (hlinear : ∀ h,|B h| ≤ C*(1+|h|))
    (hlower : ∀ h t,admissible (d-1) h t → B h ≤ endpoint (d-1) G h t)
    (hcutoff : ∃ ε0 : ℝ,0 < ε0 ∧ ∀ ε : ℝ,0 < ε → ε < ε0 → ∀ h t,
      admissible (d-1) h t → -C*(1+|h|) ≤ endpoint (d-1) (cutoffWeight G ε) h t) :
  let μ : Measure (E d) := mu d hd S.K S.compact hcap
  let N := fun ρ : ℝ =>  (∫ x,(ψ x*W (probabilityVacancy d μ (ρ^2)) x)*
    B (curvature (probabilityVacancy d μ (ρ^2)) x))/ell ρ
  (∀ δ : ℝ,0 < δ → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),N ρ ≤ δ) ∧
    limsup (fun ρ : ℝ =>  (N ρ : EReal)) (𝓝[>] (0 : ℝ)) ≤ 0 := by
  exact Proofs.proposition_5_1 d hd S hg hcap s he hs ψ hψ hone G B hG hB C hC hlinear hlower hcutoff

theorem lemma_6_1 : ∃ Δ : ℝ,0 < Δ ∧ ∀ t p : ℝ,0 ≤ t → t ≤ 2 → -2 ≤ p →
  (329/500 : ℝ)*(p-(4/53 : ℝ)*t)+Δ ≤ cubic t p := by
  exact Proofs.lemma_6_1

theorem corollary_6_2 : D 3 < 102/49 := by
  exact Proofs.corollary_6_2

theorem theorem_6_3 :
  (∀ m : ℕ,2  ≤  m → obstruction m ≤ scalarValue m) ∧
  Tendsto scalarValue atTop (𝓝 (Real.exp (-2))) ∧
  (1/13 : ℝ) ≤ scalarValue 2 ∧ scalarValue 2 < (4/49 : ℝ) := by
  exact Proofs.theorem_6_3

theorem lemma_7_1 (d C0 : ℕ) (hd : 3 ≤ d)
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
  exact Proofs.lemma_7_1 d C0 hd K F hK hcap hz hF hFK hFmass c η hc hη G hGF hC0 C

end PalomarHarmonic
