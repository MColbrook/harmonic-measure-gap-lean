module

public import ActualRootMinorantBudget
public import CutoffMinorantDifference
public import SmoothApplicationCutoffs

@[expose] public section


/-! Actual Proposition5.1 for arbitrary compact smooth source cutoffs equal
to one on a sufficiently large normalized ball. A genuine wide cutoff is
used only as an intermediate, and its difference has actual O(1) numerator
by the checked exterior energy. The full Borel minorant class is retained. -/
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

theorem actual_root_borel_minorant_numerator_upper_large_cutoff (hd : 3≤d)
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
    {s : ℝ≥0} (hExact : IsExactDimensional (S.codedMeasure ν) s)
    (hs : (d : ℝ)-1<(s : ℝ))
    (ψ : Euclidean d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hψBounds : ∀x,0≤ψ x ∧ ψ x≤1)
    (hOne : ∀y∈closedBall (0 : Euclidean d) 1,∀ᶠ x in 𝓝 y,ψ x=1)
    {G B : ℝ→ℝ} (hG : Relaxation.IsWeight G) (hBm : Measurable B)
    (CB : ℝ) (hCB : 0≤CB) (hBlinear : ∀h,|B h|≤CB*(1+|h|))
    (hLower : ∀h t,Relaxation.EndpointAdmissible (d-1) h t → B h≤Relaxation.endpoint (d-1) G h t)
    (hCutoff : ∃ε0 : ℝ,0<ε0 ∧ ∀ε : ℝ,0<ε → ε<ε0 → ∀h t,
      Relaxation.EndpointAdmissible (d-1) h t →
        -CB*(1+|h|)≤Relaxation.endpoint (d-1) (Relaxation.cutoffWeight G ε) h t) :
    ∀δ : ℝ,0<δ → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      (∫x,(ψ x*energyWeight (normalizedHeatVacancy d S ν [] (ρ^2)) x)*
        B (curvature (normalizedHeatVacancy d S ν [] (ρ^2)) x))/Heat.logScale ρ≤δ := by
  obtain ⟨φ,hφ,hcφ,hφ0,hφle,hφOne,hφSupp⟩ := Heat.exists_wide_smooth_cutoff d
  have hφB : ∀x,0≤φ x ∧ φ x≤1 := fun x => ⟨hφ0 x,hφle x⟩
  have hEq : ∀x∈ball (0 : Euclidean d) 1,ψ x=φ x := by
    intro x hx
    have hx1 : x∈closedBall (0 : Euclidean d) 1 := ball_subset_closedBall hx
    have hψx : ψ x=1 := (hOne x hx1).self_of_nhds
    have hφx : φ x=1 := (hφOne x (closedBall_subset_closedBall (by norm_num) hx1)).self_of_nhds
    exact hψx.trans hφx.symm
  obtain ⟨C,hC,hDiff⟩ := actual_cutoff_minorant_difference_bounded d S hd hHalf ν hcap hE
    ψ φ hψ.continuous hφ.continuous hcψ hcφ hψBounds hφB hEq B hBm CB hCB hBlinear
  have hBase := actual_root_borel_minorant_numerator_upper d S hd hHom hB hHalf hInto ν hcap hE
    p hp hp1 hlower hExact hs φ hφ hcφ hφB hφOne hφSupp hG hBm CB hCB hBlinear hLower hCutoff
  have hRemainder : Tendsto (fun ρ : ℝ => C/Heat.logScale ρ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    Heat.logScale_tendsto.const_div_atTop C
  intro δ hδ
  filter_upwards [hBase (δ/2) (half_pos hδ),hDiff,
    Heat.logScale_tendsto.eventually (eventually_ge_atTop 1),
    (tendsto_order.mp hRemainder).2 (δ/2) (half_pos hδ)] with ρ hBρ hDρ hEll hRem
  let v := normalizedHeatVacancy d S ν [] (ρ^2)
  let Nψ := ∫x,(ψ x*energyWeight v x)*B (curvature v x)
  let Nφ := ∫x,(φ x*energyWeight v x)*B (curvature v x)
  have hNumerator : Nψ≤Nφ+C := by
    have h := (le_abs_self (Nψ-Nφ)).trans hDρ
    linarith
  have hL : 0<Heat.logScale ρ := lt_of_lt_of_le zero_lt_one hEll
  calc
    Nψ/Heat.logScale ρ≤(Nφ+C)/Heat.logScale ρ := div_le_div_of_nonneg_right hNumerator hL.le
    _=Nφ/Heat.logScale ρ+C/Heat.logScale ρ := by ring
    _≤δ/2+δ/2 := add_le_add hBρ hRem.le
    _=δ := by ring

theorem actual_root_minorant_numerator_upper_large_cutoff (hd : 3≤d)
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
    {s : ℝ≥0} (hExact : IsExactDimensional (S.codedMeasure ν) s)
    (hs : (d : ℝ)-1<(s : ℝ))
    (ψ : Euclidean d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hψBounds : ∀x,0≤ψ x ∧ ψ x≤1)
    (hOne : ∀y∈closedBall (0 : Euclidean d) 1,∀ᶠ x in 𝓝 y,ψ x=1)
    :
    ∀G B : ℝ→ℝ,Relaxation.IsMinorant (d-1) G B →
      ∀δ : ℝ,0<δ → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
        (∫x,(ψ x*energyWeight (normalizedHeatVacancy d S ν [] (ρ^2)) x)*
          B (curvature (normalizedHeatVacancy d S ν [] (ρ^2)) x))/Heat.logScale ρ≤δ := by
  intro G B hGB
  obtain ⟨CB,hCB,hLinear,hCutoff⟩ := hGB.uniform_bound
  exact actual_root_borel_minorant_numerator_upper_large_cutoff d S hd hHom hB hHalf hInto ν hcap hE
    p hp hp1 hlower hExact hs ψ hψ hcψ hψBounds hOne
    hGB.weight hGB.continuous.measurable CB hCB hLinear hGB.lower hCutoff

end HarmonicMeasure.Annular
