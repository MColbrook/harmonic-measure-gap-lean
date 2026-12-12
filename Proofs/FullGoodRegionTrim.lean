module

public import WeightedGoodRegionBudget

@[expose] public section


/-!
Monotonicity of the gradient threshold gives a common range of heat scales for the two-filter trimming estimate in Lemma 4.3.
-/
noncomputable section
open Filter Set MeasureTheory Metric
open HarmonicMeasure.SelfSimilar HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace
namespace HarmonicMeasure.Annular
open Potential
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096
variable {I : Type*} [Fintype I] [Nonempty I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]
variable (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))

theorem actualAnnularGoodRegion_antitone (ν : Measure (ℕ→I)) (ρ : ℝ) (hρ : 0 < ρ)
    {β γ : ℝ} (hβγ : β ≤ γ) :
    actualAnnularGoodRegion d S ν ρ hρ γ ⊆ actualAnnularGoodRegion d S ν ρ hρ β := by
  intro x hx
  obtain ⟨w,hx⟩ := mem_iUnion.mp hx
  obtain ⟨hw,y,hy,rfl⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨hw,y,⟨hy.1,hβγ.trans hy.2⟩,rfl⟩⟩

theorem actual_good_compl_energy_small_all_thresholds (hd : 3≤d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (hInto : ∀ i,S.maps i '' closedBall (0 : Euclidean d) 2⊆ball (0 : Euclidean d) 1)
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (p : ℝ) (hp : 0<p) (hp1 : p≤1)
    (hlower : ∀ i w,p*(S.codedMeasure ν).real (S.attractorCylinder w)≤
      (S.codedMeasure ν).real (S.attractorCylinder (i::w)))
    (ψ : Euclidean d → ℝ) (hψ : Measurable ψ)
    (hψBounds : ∀ x,0≤ψ x ∧ ψ x≤1) (hcψ : HasCompactSupport ψ) :
    ∀ η : ℝ,0 < η → ∃ β0 : ℝ,0 < β0 ∧
      ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),∀ hρ : 0 < ρ,∀ β : ℝ,0 < β → β ≤ β0 →
        let v := normalizedHeatVacancy d S ν [] (ρ^2)
        let D := (actualAnnularGoodRegion d S ν ρ hρ β)ᶜ
        IntegrableOn (fun x => ψ x*(energyWeight v x+‖rawHessian v x‖)) D ∧
          0 ≤ (∫ x in D,ψ x*(energyWeight v x+‖rawHessian v x‖))/Heat.logScale ρ ∧
          (∫ x in D,ψ x*(energyWeight v x+‖rawHessian v x‖))/Heat.logScale ρ ≤ η := by
  intro η hη
  obtain ⟨β0,hβ0,hAt⟩ := actual_compact_supported_good_compl_energy_small d S hd hHom hB hHalf
    hInto ν hcap hE p hp hp1 hlower ψ hψ hψBounds hcψ η hη
  refine ⟨β0,hβ0,?_⟩
  filter_upwards [hAt,Heat.logScale_tendsto.eventually (eventually_ge_atTop 1)] with ρ hAt hEll
  intro hρ β _hβ hβle
  dsimp only at hAt ⊢
  let v := normalizedHeatVacancy d S ν [] (ρ^2)
  let f : Euclidean d → ℝ := fun x => ψ x*(energyWeight v x+‖rawHessian v x‖)
  let D0 := (actualAnnularGoodRegion d S ν ρ hρ β0)ᶜ
  let D := (actualAnnularGoodRegion d S ν ρ hρ β)ᶜ
  have hSubset : D ⊆ D0 := compl_subset_compl.mpr
    (actualAnnularGoodRegion_antitone d S ν ρ hρ hβle)
  have hMass := actual_cylinder_mass_positive_of_adjacent_lower d S ν p hp hlower
  have hvPos (x : Euclidean d) : 0 < v x := actual_word_heat_positive d S hd hHom ν hcap hE []
    (hMass []) (ρ^2) (sq_pos_of_pos hρ) x
  have hNonneg (x : Euclidean d) : 0 ≤ f x :=
    mul_nonneg (hψBounds x).1
      (add_nonneg (pointWeight_nonnegative (v x) (gradient v x) (hvPos x)) (norm_nonneg _))
  have hInt0 : IntegrableOn f D0 := (hAt hρ).1
  have hInt : IntegrableOn f D := hInt0.mono_set hSubset
  have hMono : (∫ x in D,f x) ≤ ∫ x in D0,f x :=
    setIntegral_mono_set hInt0 (ae_of_all _ hNonneg) (ae_of_all _ fun x hx => hSubset hx)
  have hEllPos : 0 < Heat.logScale ρ := lt_of_lt_of_le zero_lt_one hEll
  refine ⟨hInt,div_nonneg (integral_nonneg hNonneg) hEllPos.le,?_⟩
  exact (div_le_div_of_nonneg_right hMono hEllPos.le).trans (hAt hρ).2


/-- Literal real energy ratio. The irrelevant nonpositive heat-scale branch is
zero; all claimed limits are taken through positive scales. -/
def actualGoodComplEnergyRatio (ν : Measure (ℕ→I)) (ψ : Euclidean d→ℝ) (β ρ : ℝ) : ℝ :=
  if hρ : 0 < ρ then
    (∫ x in (actualAnnularGoodRegion d S ν ρ hρ β)ᶜ,
      ψ x*(energyWeight (normalizedHeatVacancy d S ν [] (ρ^2)) x+
        ‖rawHessian (normalizedHeatVacancy d S ν [] (ρ^2)) x‖))/Heat.logScale ρ
  else 0

theorem actual_good_compl_energy_iterated_limsup (hd : 3≤d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (hInto : ∀ i,S.maps i '' closedBall (0 : Euclidean d) 2⊆ball (0 : Euclidean d) 1)
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (p : ℝ) (hp : 0<p) (hp1 : p≤1)
    (hlower : ∀ i w,p*(S.codedMeasure ν).real (S.attractorCylinder w)≤
      (S.codedMeasure ν).real (S.attractorCylinder (i::w)))
    (ψ : Euclidean d → ℝ) (hψ : Measurable ψ)
    (hψBounds : ∀ x,0≤ψ x ∧ ψ x≤1) (hcψ : HasCompactSupport ψ) :
    Tendsto (fun β : ℝ => limsup (fun ρ : ℝ => actualGoodComplEnergyRatio d S ν ψ β ρ)
      (𝓝[>] (0 : ℝ))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨β0,hβ0,hAll⟩ := actual_good_compl_energy_small_all_thresholds d S hd hHom hB hHalf
    hInto ν hcap hE p hp hp1 hlower ψ hψ hψBounds hcψ (ε/2) (half_pos hε)
  have hβEvent : ∀ᶠ β : ℝ in 𝓝[>] (0 : ℝ),0 < β ∧ β ≤ β0 :=
    (show ∀ᶠ β : ℝ in 𝓝[>] (0 : ℝ),0 < β from self_mem_nhdsWithin).and
      ((eventually_le_nhds hβ0).filter_mono nhdsWithin_le_nhds)
  filter_upwards [hβEvent] with β hβ
  have hBounds : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ actualGoodComplEnergyRatio d S ν ψ β ρ ∧
        actualGoodComplEnergyRatio d S ν ψ β ρ ≤ ε/2 := by
    filter_upwards [hAll,(show ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),0 < ρ from self_mem_nhdsWithin)] with ρ hAt hρ
    simpa only [actualGoodComplEnergyRatio,dif_pos hρ] using (hAt hρ β hβ.1 hβ.2).2
  have hBounded : (𝓝[>] (0 : ℝ)).IsBoundedUnder (· ≤ ·)
      (fun ρ : ℝ => actualGoodComplEnergyRatio d S ν ψ β ρ) :=
    ⟨ε/2,hBounds.mono fun _ h => h.2⟩
  have hCobounded : (𝓝[>] (0 : ℝ)).IsCoboundedUnder (· ≤ ·)
      (fun ρ : ℝ => actualGoodComplEnergyRatio d S ν ψ β ρ) :=
    isCoboundedUnder_le_of_eventually_le _ (hBounds.mono fun _ h => h.1)
  have hLow : 0 ≤ limsup (fun ρ : ℝ => actualGoodComplEnergyRatio d S ν ψ β ρ)
      (𝓝[>] (0 : ℝ)) := by
    apply le_limsup_of_le hBounded
    intro b hb
    obtain ⟨ρ,h1,h2⟩ := (hBounds.and hb).exists
    exact h1.1.trans h2
  have hHigh : limsup (fun ρ : ℝ => actualGoodComplEnergyRatio d S ν ψ β ρ)
      (𝓝[>] (0 : ℝ)) ≤ ε/2 :=
    limsup_le_of_le hCobounded (hBounds.mono fun _ h => h.2)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hLow]
  exact hHigh.trans_lt (half_lt_self hε)

end HarmonicMeasure.Annular
