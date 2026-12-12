module

public import ActualRootMinorantBudget
public import GeneralWeightedTrim
public import SmoothApplicationCutoffs
public import CodedHeatReduction

@[expose] public section


/-! Actual scalar reduction for a genuinely normalized coded minimizing
measure. The previously conditional heat transport is applied with both
geometric inputs now proved: global trimming and the literal minorant
numerator. The actual adjacent-cylinder mass bound and exact dimension are
explicit source prerequisites, not assumed desired scalar inequalities. -/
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

theorem actual_coded_scalar_bound (hd : 3≤d)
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
 :
    (s : ℝ)≤(d : ℝ)-1+Relaxation.value (d-1) := by
  obtain ⟨ψ,hψ,hcψ,hψ0,hψle,hOne,hSupp⟩ := Heat.exists_wide_smooth_cutoff d
  have hψBounds : ∀x,0≤ψ x ∧ ψ x≤1 := fun x => ⟨hψ0 x,hψle x⟩
  have hOneK : ∀y∈S.attractor,∀ᶠ x in 𝓝 y,ψ x=1 := fun y hy =>
    hOne y (closedBall_subset_closedBall (by norm_num) (hHalf hy))
  have hInto' : ∀i,MapsTo (S.maps i) (closedBall (0 : Euclidean d) 1) (closedBall 0 1) := by
    intro i x hx
    exact ball_subset_closedBall (hInto i ⟨x,closedBall_subset_closedBall (by norm_num) hx,rfl⟩)
  exact Heat.coded_scalar_bound_of_geometric_estimates d S hd ν hcap hE hHalf p hp hp1 hlower
    hExact hs ψ hψ hcψ hψ0 hψle hOneK
    (actual_compact_cutoff_trim_estimate d S hd hHom hB hHalf hInto' ν hcap hE p hp hp1 hlower
      ψ hψ.continuous.measurable hψBounds hcψ)
    (actual_root_minorant_numerator_upper d S hd hHom hB hHalf hInto ν hcap hE p hp hp1 hlower
      hExact hs ψ hψ hcψ hψBounds hOne hSupp)

end HarmonicMeasure.Annular
