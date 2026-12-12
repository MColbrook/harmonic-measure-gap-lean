module

public import SelfSimilarRelaxationBound
public import MeshExpandedBallGeometry

@[expose] public section


/-! Application to the literal approximation constructor: all normalized
homothetic geometry is derived from the centre/mesh inequalities. The
canonical probability is on the original half-ball attractor; the proved
carrier extension is used internally to supply the normalized source ball. -/
noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory
open HarmonicMeasure.Potential HarmonicMeasure.SelfSimilar
open scoped NNReal ENNReal
namespace HarmonicMeasure.Approximation
variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]

theorem meshAffineSystem_canonical_relaxation_bound
    (d : ℕ) [NeZero d] (hd : 3≤d)
    (z : I→Euclidean d) (m : I→NNReal) (hm : ∀i,m i≠0) (hsmall : ∀i,m i≤1)
    (hz : ∀i,‖z i‖≤(1/4 : ℝ))
    (hsep : ∀i j,i≠j → max (m i : ℝ) (m j : ℝ)<dist (z i) (z j))
    (L : NNReal) (hL : (4 : NNReal)≤L)
    (hcap : newtonianCapacityOn d (meshAffineSystem z m hm hsmall hz hsep L hL).attractor≠0) :
    (upperHausdorffDim (canonicalEquilibriumProbability d hd
      (meshAffineSystem z m hm hsmall hz hsep L hL).attractor
      (meshAffineSystem z m hm hsmall hz hsep L hL).attractor_compact hcap : Measure (Euclidean d))).toReal≤
        (d : ℝ)-1+HarmonicMeasure.Relaxation.value (d-1) := by
  let S := meshSystemCarrierTwo z m hm hsmall hz hsep L hL
  have hHom : ∀i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ)•y := by
    intro i y
    simp only [S,meshSystemCarrierTwo_maps_formula,meshSystemCarrierTwo_ratio,smul_zero,add_zero]
  have hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2) :=
    (meshSystemCarrierTwo_attractor_halfBall z m hm hsmall hz hsep L hL).trans ball_subset_closedBall
  have hcapS : newtonianCapacityOn d S.attractor≠0 := by
    simpa only [S,meshSystemCarrierTwo_attractor] using hcap
  have h := HarmonicMeasure.Paper.canonical_selfSimilar_relaxation_bound d S hd hHom
    (meshSystemCarrierTwo_contains_ball_two z m hm hsmall hz hsep L hL) hHalf
    (meshSystemCarrierTwo_double_ball_inside_unitBall z m hm hsmall hz hsep L hL) hcapS
  simpa only [S,meshSystemCarrierTwo_attractor] using h

end HarmonicMeasure.Approximation
