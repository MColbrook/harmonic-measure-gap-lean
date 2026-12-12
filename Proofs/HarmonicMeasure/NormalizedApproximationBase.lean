module

public import HarmonicMeasure.NormalizedSelfSimilarApproximation
public import FullSetBaseApproximation
public import SelectedDimensionLowerLimit

@[expose] public section


/-! The genuine single-scale full-source construction supplies the base branch.
No empty-rich-set surrogate is used. All convergence and exact-dimension data
come from the checked actual net, energy and canonical-measure construction. -/
noncomputable section
open Filter Set Function MeasureTheory Metric
open HarmonicMeasure.Potential HarmonicMeasure.WitnessEntropy
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

set_option backward.isDefEq.respectTransparency false in
 theorem exists_normalized_approximation_below_newtonian_exponent
    (d : ℕ) [NeZero d] (hd : 3 ≤ d)
    (E : Set (GridSpace d)) (hE : IsCompact E) (hcapE : newtonianCapacityOn d E≠0)
    (hz : ∀ x∈E,‖x‖ ≤ (1/4 : ℝ)) (A : ℕ → ℝ) (hA : ∀ j,2 ≤ A j)
    (target : ℝ) (hTarget : target ≤ (d : ℝ)-2) :
    Nonempty (NormalizedSelfSimilarApproximation d hd E hE hcapE A target) := by
  obtain ⟨L,hL,hMono,hLlim,r,hrMono,hrLim,hcap,hCap,hProb,hCharge,hGeometry,s,hExact⟩ :=
    exists_normalized_full_set_base_approximation d hd E hE hcapE hz A
      (fun j => (by norm_num : (0 : ℝ) ≤ 2).trans (hA j))
  let Sn := fun j => fullSetMeshSystem d E hE hz L hL (r j)
  have hLower (j : ℕ) : target ≤ (s j : ℝ) := hTarget.trans (hExact j).2.2
  have hUpper (j : ℕ) : (s j : ℝ) ≤ d := by
    have hb := HarmonicMeasure.upperHausdorffDim_euclidean_toReal_le d
      (canonicalEquilibriumProbability d hd (Sn j).attractor (Sn j).attractor_compact (hcap j) : Measure (GridSpace d))
    rw [(hExact j).2.1] at hb
    simpa only [ENNReal.coe_toReal] using hb
  have hLiminf : target ≤ liminf (fun j => (s j : ℝ)) atTop :=
    selected_dimension_liminf_real (fun _ => target) (fun _ => 0) (fun j => (s j : ℝ))
      target d tendsto_const_nhds tendsto_const_nhds
      (Eventually.of_forall (fun j => by simpa only [sub_zero] using hLower j))
      (Eventually.of_forall hUpper)
  have hLiminfENN : ENNReal.ofReal target ≤ liminf (fun j => (s j : ENNReal)) atTop := by
    simpa only [ENNReal.ofReal_coe_nnreal] using
      selected_dimension_liminf_ennreal (fun _ => target) (fun _ => 0) (fun j => (s j : ℝ))
        target tendsto_const_nhds tendsto_const_nhds
        (Eventually.of_forall (fun j => by simpa only [sub_zero] using hLower j))
  have hTwo (j : ℕ) : Pairwise (fun i k =>
      Disjoint ((Sn j).maps i '' closedBall 0 (2 : ℝ)) ((Sn j).maps k '' closedBall 0 (2 : ℝ))) ∧
      ∀ i,(Sn j).maps i '' closedBall 0 (2 : ℝ)⊆ball 0 (1 : ℝ) := by
    exact (fullSetMeshSequence d E hE (r j)).system_expanded_balls
      (coarseMesh_le_one (r j)) hz (L (r j)) (hL (r j)) 2 (by norm_num) (by
        norm_num
        exact_mod_cast hL (r j))
  refine ⟨{
    card := fun j => (fullSetMeshSequence d E hE (r j)).card
    system := Sn
    half_ball := fun j => (hGeometry j).1
    homotheties := ?_
    separated_two := fun j => (hTwo j).1
    into_two := fun j => (hTwo j).2
    separated_prescribed := fun j => (hGeometry j).2.1
    into_prescribed := fun j => (hGeometry j).2.2.1
    nonpolar := hcap
    capacity_tendsto := hCap
    probability_tendsto := hProb
    charge_tendsto := hCharge
    dimension := s
    exact_dimension := fun j => ⟨(hExact j).1,(hExact j).2.1⟩
    dimension_liminf := hLiminf
    dimension_liminf_ennreal := hLiminfENN
  }⟩
  intro j i x
  simp only [Sn,fullSetMeshSystem,FiniteMeshAssignment.system,meshAffineSystem,affineSystem,
    affineDilation_apply,affineDilation_ratio,smul_zero,add_zero]

end HarmonicMeasure.Approximation
