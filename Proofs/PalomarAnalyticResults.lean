module

public import PalomarAnnularRegionBridges
public import ActualRootMinorantGeneral

@[expose] public section

set_option backward.proofsInPublic true


noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.SelfSimilar
open scoped ENNReal NNReal Topology InnerProductSpace ContDiff
namespace PalomarHarmonic.IFS
variable {d : ℕ} [NeZero d]

theorem canonicalSymbolic_child_mass (S : IFS d) [Nonempty (Fin S.card)]
    (hg : Geometry S 1 2) (hd : 3 ≤ d) (hcap : capacity d S.K ≠ 0) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ ∀ i w,
      p * ((S.ballNative hg).codedMeasure (S.canonicalSymbolic hg hd hcap)).real
        ((S.ballNative hg).attractorCylinder w) ≤
      ((S.ballNative hg).codedMeasure (S.canonicalSymbolic hg hd hcap)).real
        ((S.ballNative hg).attractorCylinder (i::w)) := by
  letI : IsProbabilityMeasure (S.canonicalSymbolic hg hd hcap) :=
    S.canonicalSymbolic_probability hg hd hcap
  have hInto1 : ∀ i,MapsTo ((S.ballNative hg).maps i) (closedBall (0 : E d) 1)
      (closedBall 0 1) := by
    intro i x hx
    exact ball_subset_closedBall (S.ballNative_into_two hg i
      ⟨x,closedBall_subset_closedBall (by norm_num) hx,rfl⟩)
  have hcapN : HarmonicMeasure.Potential.newtonianCapacityOn d (S.ballNative hg).attractor ≠ 0 := by
    simpa only [ballNative_attractor, capacity_eq_native] using hcap
  exact HarmonicMeasure.Heat.coded_minimizer_uniform_child_mass_lower_bound d hd
    (S.ballNative hg) (S.ballNative_homotheties hg) (S.ballNative_contains_ball_two hg)
    (S.ballNative_half hg) hInto1 hcapN (S.canonicalSymbolic hg hd hcap)
    (S.canonicalSymbolic_energy hg hd hcap)

end PalomarHarmonic.IFS
namespace PalomarHarmonic.Proofs

theorem lemma_4_2 (d : ℕ) (hd : 3 ≤ d) (S : IFS d) (hg : Geometry S 1 2)
    (hcap : capacity d S.K ≠ 0) (s : NNReal)
    (he : ExactDim (mu d hd S.K S.compact hcap : Measure (E d)) s) (hs : (d : ℝ)-1 < (s : ℝ))
    (ψ : E d→ℝ) (hψ : Test ψ) (hone : ∀ y∈S.K,∀ᶠ x in 𝓝 y,ψ x=1) :
  let μ : Measure (E d) := mu d hd S.K S.compact hcap
  Tendsto (fun ρ : ℝ =>  (∫ x,ψ x*W (probabilityVacancy d μ (ρ^2)) x)/ell ρ)
    (𝓝[>] (0 : ℝ)) (𝓝 ((s : ℝ)-(d : ℝ)+2)) ∧
  (∀ ε : ℝ,0 < ε → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
    (s : ℝ)-(d : ℝ)+1-ε ≤ (∫ x,ψ x*Hnn (probabilityVacancy d μ (ρ^2)) x)/ell ρ) := by
  letI : NeZero d := ⟨by omega⟩
  letI : Nonempty (Fin S.card) := S.alphabet_nonempty
  let ν := S.canonicalSymbolic hg hd hcap
  letI : IsProbabilityMeasure ν := S.canonicalSymbolic_probability hg hd hcap
  have hcapN : HarmonicMeasure.Potential.newtonianCapacityOn d (S.ballNative hg).attractor ≠ 0 := by
    simpa only [IFS.ballNative_attractor, capacity_eq_native] using hcap
  have hE := S.canonicalSymbolic_energy hg hd hcap
  obtain ⟨p,hp,hp1,hLower⟩ := S.canonicalSymbolic_child_mass hg hd hcap
  have hExact : HarmonicMeasure.IsExactDimensional ((S.ballNative hg).codedMeasure ν) s := by
    rw [S.canonicalSymbolic_code hg hd hcap]
    exact (ExactDim_iff_native _ _).mp he
  have hOne : ∀ y∈(S.ballNative hg).attractor,∀ᶠ x in 𝓝 y,ψ x=1 := by
    simpa only [IFS.ballNative_attractor] using hone
  have hResult := HarmonicMeasure.Heat.coded_heat_dimension d (S.ballNative hg) hd ν
    hcapN hE (S.ballNative_half hg) p hp hp1 hLower hExact hs ψ hψ.1 hψ.2.1
    (fun x => (hψ.2.2 x).1) (fun x => (hψ.2.2 x).2) hOne
  dsimp only [ν] at hResult
  simpa only [←S.probabilityVacancy_eq_native_root hg hd hcap,
    ←W_eq_native, ←Hnn_eq_native, ell, HarmonicMeasure.Heat.logScale] using hResult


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
  letI : NeZero d := ⟨by omega⟩
  letI : Nonempty (Fin S.card) := S.alphabet_nonempty
  let ν := S.canonicalSymbolic hg hd hcap
  letI : IsProbabilityMeasure ν := S.canonicalSymbolic_probability hg hd hcap
  have hcapN : HarmonicMeasure.Potential.newtonianCapacityOn d (S.ballNative hg).attractor ≠ 0 := by
    simpa only [IFS.ballNative_attractor, capacity_eq_native] using hcap
  have hE := S.canonicalSymbolic_energy hg hd hcap
  obtain ⟨p,hp,hp1,hLower⟩ := S.canonicalSymbolic_child_mass hg hd hcap
  dsimp only
  constructor
  · intro ψ hψ hψB hcψ
    have hn := HarmonicMeasure.Annular.paper_good_compl_energy_iterated_limsup d
      (S.ballNative hg) hd (S.ballNative_homotheties hg)
      (S.ballNative_contains_ball_two hg) (S.ballNative_half hg) (S.ballNative_into_two hg)
      ν hcapN hE p hp hp1 hLower ψ hψ hψB hcψ
    apply hn.congr'
    exact Filter.Eventually.of_forall fun β => by
      have heq : (badEnergyRatio S (mu d hd S.K S.compact hcap) ψ β) =ᶠ[𝓝[>] (0 : ℝ)]
          HarmonicMeasure.Annular.paperGoodComplEnergyRatio d (S.ballNative hg) ν ψ β := by
        filter_upwards [self_mem_nhdsWithin] with ρ hρ
        exact S.badEnergyRatio_eq_native hg hd hcap ψ β hρ
      exact (Filter.limsup_congr heq).symm
  · intro β hβ
    obtain ⟨L,κ,c,hL,hκ,hκ1,hc,hn⟩ :=
      HarmonicMeasure.Annular.paper_good_region_uniform_tangent_radius d (S.ballNative hg)
        hd (S.ballNative_homotheties hg) (S.ballNative_contains_ball_two hg)
        (S.ballNative_half hg) (S.ballNative_into_two hg) ν hcapN hE p hp hp1 hLower β hβ
    refine ⟨L,κ,c,hL,hκ,hκ1,hc,?_⟩
    intro ρ hρ w x hx hxw
    rw [S.goodRegion_eq_native hg hd hcap hρ β] at hx
    have hxw' : x∈(S.ballNative hg).wordMap w ''
        HarmonicMeasure.Annular.parentAnnulus d (S.ballNative hg) := by
      simpa only [←S.annulus_eq_native hg, IFS.ballNative_wordMap] using hxw
    have hr := hn ρ hρ w x hx hxw'
    dsimp only [ν] at hr
    simpa only [←S.probabilityVacancy_eq_native_root hg hd hcap,
      ←H_eq_native, ←W_eq_native, IFS.ballNative_wordRatio,
      ←IFS.ContactRadius_iff_native] using hr


end PalomarHarmonic.Proofs
