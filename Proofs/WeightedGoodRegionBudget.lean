module

public import GoodRegionExteriorBudget
public import WeightedDomainSupport
public import LogarithmicRates

@[expose] public section


/-! Actual global cutoff energy outside the genuine annular gradient-threshold good region.
The threshold is chosen before all sufficiently small scales. The full complement is
covered by the ancestor losses, terminal energies and genuine exterior transition.
The Bochner integrability conclusion is part of the checked statement. -/
noncomputable section
open Filter Set MeasureTheory Metric
open HarmonicMeasure.SelfSimilar HarmonicMeasure.Contact HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology ContDiff Laplacian BoundedContinuousFunction
namespace HarmonicMeasure.Annular
open Potential
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096
variable {I : Type*} [Fintype I] [Nonempty I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]
variable (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))

theorem actual_compact_supported_good_compl_energy_small (hd : 3≤d)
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
    ∀ η : ℝ,0<η → ∃ β : ℝ,0<β ∧ ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),∀ hρ : 0<ρ,
      let v := normalizedHeatVacancy d S ν [] (ρ^2)
      let D := (actualAnnularGoodRegion d S ν ρ hρ β)ᶜ
      IntegrableOn (fun x => ψ x*(energyWeight v x+‖rawHessian v x‖)) D ∧
        (∫ x in D,ψ x*(energyWeight v x+‖rawHessian v x‖))/Heat.logScale ρ≤η := by
  obtain ⟨R₀,hR₀⟩ := hcψ.isCompact.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (fun x : Euclidean d => x) (tsupport ψ))
  let R : ℝ := |R₀|+1
  have hR : 1≤R := by dsimp only [R];linarith [abs_nonneg R₀]
  have hSupp : tsupport ψ⊆closedBall (0 : Euclidean d) R := by
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    exact (hR₀ x hx).trans ((le_abs_self R₀).trans (by dsimp only [R];linarith))
  obtain ⟨M,hM,hBudget⟩ := actual_bounded_ball_good_compl_log_budget d S hd hHom hB hHalf hInto ν
    hcap hE p hp hp1 hlower R hR
  have hMass := actual_cylinder_mass_positive_of_adjacent_lower d S ν p hp hlower
  let c : ℝ := -Real.log (S.maxRatio : ℝ)
  have hc : 0<c := neg_pos.mpr (Real.log_neg (maximal_contraction_real_pos S) (by exact_mod_cast S.maxRatio_lt_one))
  intro η hη
  let δ : ℝ := η/(2*(2+1/c))
  have hDpos : 0<2+1/c := by positivity
  have hδ : 0<δ := div_pos hη (by positivity)
  have hδprod : δ*(2+1/c)=η/2 := by
    dsimp only [δ]
    field_simp [hc.ne',hDpos.ne'] <;> ring
  obtain ⟨β,hβ,hAll⟩ := hBudget δ hδ
  refine ⟨β,hβ,?_⟩
  have hRemainder : Tendsto (fun ρ : ℝ => M/Heat.logScale ρ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    Heat.logScale_tendsto.const_div_atTop M
  have hρ1 : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),ρ<1 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ)<1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hAll,hρ1,Heat.logScale_tendsto.eventually (eventually_ge_atTop 1),
    (tendsto_order.mp hRemainder).2 (η/2) (half_pos hη)] with ρ hAt hρOne hEll hRem
  intro hρ
  dsimp only
  let v := normalizedHeatVacancy d S ν [] (ρ^2)
  have hv : ContDiff ℝ 3 v := actual_normalized_heat_contDiff_three d S hd ν hcap hE [] (ρ^2) (sq_pos_of_pos hρ)
  have hvPos (x : Euclidean d) : 0<v x := actual_word_heat_positive d S hd hHom ν hcap hE []
    (hMass []) (ρ^2) (sq_pos_of_pos hρ) x
  have hUnit := hAt hρ
  let D : Set (Euclidean d) := (actualAnnularGoodRegion d S ν ρ hρ β)ᶜ
  have hD : MeasurableSet D := (actualAnnularGoodRegion_measurable d S hd hHom ν hcap hE ρ hρ β).compl
  have hWeighted := ball_supported_weighted_integral_le d v ψ R hv.continuous.measurable hvPos hψ hψBounds hSupp D hD hUnit.1
  refine ⟨hWeighted.1,?_⟩
  let L : ℝ := Heat.logScale ρ
  have hL : 0<L := lt_of_lt_of_le zero_lt_one hEll
  have hBound : (∫ x in D,
      ψ x*(energyWeight v x+‖rawHessian v x‖))≤δ*(2+L/c)+M := hWeighted.2.trans hUnit.2
  have hDiv : (2*δ)/L≤2*δ := div_le_self (by positivity) hEll
  calc
    (∫ x in D,
        ψ x*(energyWeight v x+‖rawHessian v x‖))/L≤(δ*(2+L/c)+M)/L :=
      div_le_div_of_nonneg_right hBound hL.le
    _=(2*δ)/L+δ/c+M/L := by field_simp [hc.ne',hL.ne'] <;> ring
    _≤2*δ+δ/c+M/L := add_le_add (add_le_add hDiv le_rfl) le_rfl
    _=δ*(2+1/c)+M/L := by ring
    _≤η/2+η/2 := by rw [hδprod];exact add_le_add le_rfl hRem.le
    _=η := by ring

end HarmonicMeasure.Annular
