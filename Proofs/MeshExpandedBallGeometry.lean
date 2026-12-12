module

public import HarmonicMeasure.MeshCarrierTwo

@[expose] public section


/-! Literal enlarged closed-ball separation and open parent-ball containment
for the actual mesh/L homotheties. This supplies both the source's radius-two
normalization and every prescribed enlargement A with 2*A<=L. It reuses the
attributed actual affine radius estimate from MeshCarrierTwo; the physical
maps remain exactly those of the original half-ball construction. -/
noncomputable section
set_option autoImplicit false
open Set Metric
open scoped NNReal
namespace HarmonicMeasure.Approximation
variable {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [Nontrivial X] [ProperSpace X] [Fintype I]

theorem meshSystemCarrierTwo_expanded_balls
    (z : I→X) (m : I→NNReal) (hm : ∀i,m i≠0) (hsmall : ∀i,m i≤1)
    (hz : ∀i,‖z i‖≤(1/4 : ℝ))
    (hsep : ∀i j,i≠j → max (m i : ℝ) (m j : ℝ)<dist (z i) (z j))
    (L : NNReal) (hL : (4 : NNReal)≤L) (A : ℝ) (hA : 0≤A) (hScale : 2*A≤(L : ℝ)) :
    Pairwise (fun i j=>Disjoint
      ((meshSystemCarrierTwo z m hm hsmall hz hsep L hL).maps i '' closedBall (0 : X) A)
      ((meshSystemCarrierTwo z m hm hsmall hz hsep L hL).maps j '' closedBall (0 : X) A)) ∧
    ∀i,(meshSystemCarrierTwo z m hm hsmall hz hsep L hL).maps i '' closedBall (0 : X) A⊆ball (0 : X) 1 := by
  let S := meshSystemCarrierTwo z m hm hsmall hz hsep L hL
  have hLreal : (4 : ℝ)≤L := by exact_mod_cast hL
  have hLpos : (0 : ℝ)<L := by linarith
  have hRadius (i : I) : (meshRatio m L i : ℝ)*A≤(m i : ℝ)/2 := by
    change ((m i : ℝ)/(L : ℝ))*A≤(m i : ℝ)/2
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hLpos).mpr
    have h := mul_le_mul_of_nonneg_right hScale (m i).coe_nonneg
    nlinarith only [h]
  have hSum (i j : I) :
      (meshRatio m L i : ℝ)*A+(meshRatio m L j : ℝ)*A≤max (m i : ℝ) (m j : ℝ) := by
    have hi := hRadius i
    have hj := hRadius j
    nlinarith [le_max_left (m i : ℝ) (m j : ℝ),le_max_right (m i : ℝ) (m j : ℝ)]
  refine ⟨?_,?_⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro x ⟨u,hu,hux⟩ ⟨v,hv,hvx⟩
    have hi := affineDilation_radius_bound (z i) (meshRatio m L i) (meshRatio_ne_zero m hm L hL i) A u hu
    have hj := affineDilation_radius_bound (z j) (meshRatio m L j) (meshRatio_ne_zero m hm L hL j) A v hv
    change dist (S.maps i u) (z i)≤_ at hi
    change dist (S.maps j v) (z j)≤_ at hj
    rw [hux] at hi
    rw [hvx] at hj
    have ht := dist_triangle (z i) x (z j)
    rw [dist_comm (z i) x] at ht
    have hs := hSum i j
    linarith [hsep i j hij]
  · intro i x hx
    obtain ⟨u,hu,rfl⟩ := hx
    have hi := affineDilation_radius_bound (z i) (meshRatio m L i) (meshRatio_ne_zero m hm L hL i) A u hu
    have ht := norm_le_norm_sub_add (S.maps i u) (z i)
    rw [←dist_eq_norm] at ht
    change dist (S.maps i u) (z i)≤_ at hi
    have hmi : (m i : ℝ)≤1 := by exact_mod_cast hsmall i
    have hr := hRadius i
    apply mem_ball_zero_iff.mpr
    change ‖S.maps i u‖<1
    linarith [hz i]

theorem meshSystemCarrierTwo_double_ball_inside_unitBall
    (z : I→X) (m : I→NNReal) (hm : ∀i,m i≠0) (hsmall : ∀i,m i≤1)
    (hz : ∀i,‖z i‖≤(1/4 : ℝ))
    (hsep : ∀i j,i≠j → max (m i : ℝ) (m j : ℝ)<dist (z i) (z j))
    (L : NNReal) (hL : (4 : NNReal)≤L) :
    ∀i,(meshSystemCarrierTwo z m hm hsmall hz hsep L hL).maps i '' closedBall (0 : X) 2⊆ball (0 : X) 1 := by
  exact (meshSystemCarrierTwo_expanded_balls z m hm hsmall hz hsep L hL 2 (by norm_num)
    (by exact_mod_cast hL)).2

theorem meshAffineSystem_expanded_balls
    (z : I→X) (m : I→NNReal) (hm : ∀i,m i≠0) (hsmall : ∀i,m i≤1)
    (hz : ∀i,‖z i‖≤(1/4 : ℝ))
    (hsep : ∀i j,i≠j → max (m i : ℝ) (m j : ℝ)<dist (z i) (z j))
    (L : NNReal) (hL : (4 : NNReal)≤L) (A : ℝ) (hA : 0≤A) (hScale : 2*A≤(L : ℝ)) :
    Pairwise (fun i j=>Disjoint
      ((meshAffineSystem z m hm hsmall hz hsep L hL).maps i '' closedBall (0 : X) A)
      ((meshAffineSystem z m hm hsmall hz hsep L hL).maps j '' closedBall (0 : X) A)) ∧
    ∀i,(meshAffineSystem z m hm hsmall hz hsep L hL).maps i '' closedBall (0 : X) A⊆ball (0 : X) 1 :=
  meshSystemCarrierTwo_expanded_balls z m hm hsmall hz hsep L hL A hA hScale

end HarmonicMeasure.Approximation
