module

public import MeshExpandedBallGeometry

@[expose] public section


/-!
Enlarged carrier balls for the mesh approximation. Invariance, separation and uniqueness of coding identify the physical attractor and its coded measures.
-/
noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory
open HarmonicMeasure.SelfSimilar
open HarmonicMeasure.SelfSimilar.SimilaritySystem
open scoped NNReal ENNReal
namespace HarmonicMeasure.Approximation
variable {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [Nontrivial X] [ProperSpace X] [Fintype I]

def meshSystemCarrierRadius
    (z : I→X) (m : I→NNReal) (hm : ∀i,m i≠0) (hsmall : ∀i,m i≤1)
    (hz : ∀i,‖z i‖≤(1/4 : ℝ))
    (hsep : ∀i j,i≠j → max (m i : ℝ) (m j : ℝ)<dist (z i) (z j))
    (L : NNReal) (hL : (4 : NNReal)≤L) (R : ℝ) (hR : 1≤R) (hScale : 2*R≤(L : ℝ)) :
    SimilaritySystem I X where
  maps := (meshAffineSystem z m hm hsmall hz hsep L hL).maps
  carrier := closedBall 0 R
  compact := isCompact_closedBall _ _
  nonempty := ⟨0,by simp [le_trans (by norm_num : (0 : ℝ)≤1) hR]⟩
  into i x hx :=
    (closedBall_subset_closedBall hR) (ball_subset_closedBall
      ((meshAffineSystem_expanded_balls z m hm hsmall hz hsep L hL R (by linarith) hScale).2 i ⟨x,hx,rfl⟩))
  contracting := (meshAffineSystem z m hm hsmall hz hsep L hL).contracting
  separated := (meshAffineSystem_expanded_balls z m hm hsmall hz hsep L hL R (by linarith) hScale).1

variable (z : I→X) (m : I→NNReal) (hm : ∀i,m i≠0) (hsmall : ∀i,m i≤1)
  (hz : ∀i,‖z i‖≤(1/4 : ℝ))
  (hsep : ∀i j,i≠j → max (m i : ℝ) (m j : ℝ)<dist (z i) (z j))
  (L : NNReal) (hL : (4 : NNReal)≤L) (R : ℝ) (hR : 1≤R) (hScale : 2*R≤(L : ℝ))

theorem meshSystemCarrierRadius_maps :
    (meshSystemCarrierRadius z m hm hsmall hz hsep L hL R hR hScale).maps=
      (meshAffineSystem z m hm hsmall hz hsep L hL).maps := rfl

theorem meshSystemCarrierRadius_ratio (i : I) :
    Dilation.ratio ((meshSystemCarrierRadius z m hm hsmall hz hsep L hL R hR hScale).maps i)=m i/L :=
  meshAffineSystem_ratio z m hm hsmall hz hsep L hL i

theorem meshSystemCarrierRadius_maps_formula (i : I) (x : X) :
    (meshSystemCarrierRadius z m hm hsmall hz hsep L hL R hR hScale).maps i x=
      z i+((m i/L : NNReal) : ℝ) • x := rfl

theorem meshSystemCarrierRadius_contains_ball :
    ball (0 : X) R⊆(meshSystemCarrierRadius z m hm hsmall hz hsep L hL R hR hScale).carrier :=
  ball_subset_closedBall

theorem meshSystemCarrierRadius_large_ball_inside_unitBall :
    ∀i,(meshSystemCarrierRadius z m hm hsmall hz hsep L hL R hR hScale).maps i '' closedBall (0 : X) R⊆ball (0 : X) 1 :=
  (meshAffineSystem_expanded_balls z m hm hsmall hz hsep L hL R (by linarith) hScale).2

theorem meshSystemCarrierRadius_coding (x : ℕ→I) :
    (meshSystemCarrierRadius z m hm hsmall hz hsep L hL R hR hScale).coding x=
      (meshAffineSystem z m hm hsmall hz hsep L hL).coding x := by
  have hCarrier : (meshAffineSystem z m hm hsmall hz hsep L hL).carrier⊆
      (meshSystemCarrierRadius z m hm hsmall hz hsep L hL R hR hScale).carrier :=
    closedBall_subset_closedBall (by linarith : (1/2 : ℝ)≤R)
  exact (coding_eq_of_carrier_extension (meshAffineSystem z m hm hsmall hz hsep L hL)
    (meshSystemCarrierRadius z m hm hsmall hz hsep L hL R hR hScale) rfl hCarrier x).symm

theorem meshSystemCarrierRadius_attractor :
    (meshSystemCarrierRadius z m hm hsmall hz hsep L hL R hR hScale).attractor=
      (meshAffineSystem z m hm hsmall hz hsep L hL).attractor := by
  have hCarrier : (meshAffineSystem z m hm hsmall hz hsep L hL).carrier⊆
      (meshSystemCarrierRadius z m hm hsmall hz hsep L hL R hR hScale).carrier :=
    closedBall_subset_closedBall (by linarith : (1/2 : ℝ)≤R)
  exact (attractor_eq_of_carrier_extension (meshAffineSystem z m hm hsmall hz hsep L hL)
    (meshSystemCarrierRadius z m hm hsmall hz hsep L hL R hR hScale) rfl hCarrier).symm

theorem meshSystemCarrierRadius_attractor_halfBall :
    (meshSystemCarrierRadius z m hm hsmall hz hsep L hL R hR hScale).attractor⊆ball (0 : X) (1/2 : ℝ) := by
  rw [meshSystemCarrierRadius_attractor]
  exact meshAffineSystem_attractor_halfBall z m hm hsmall hz hsep L hL

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [MeasurableSpace I] [TopologicalSpace I] [DiscreteTopology I] [BorelSpace I]

theorem meshSystemCarrierRadius_codedMeasure (ν : Measure (ℕ→I)) :
    (meshSystemCarrierRadius z m hm hsmall hz hsep L hL R hR hScale).codedMeasure ν=
      (meshAffineSystem z m hm hsmall hz hsep L hL).codedMeasure ν := by
  have hCodes : (meshSystemCarrierRadius z m hm hsmall hz hsep L hL R hR hScale).coding=
      (meshAffineSystem z m hm hsmall hz hsep L hL).coding :=
    funext (meshSystemCarrierRadius_coding z m hm hsmall hz hsep L hL R hR hScale)
  change ν.map _=ν.map _
  exact congrArg (fun f=>ν.map f) hCodes

end HarmonicMeasure.Approximation
