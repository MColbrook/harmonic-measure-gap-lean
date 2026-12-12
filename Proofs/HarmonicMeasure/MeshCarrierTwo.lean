module

public import HarmonicMeasure.MeshAffineSystems
public import HarmonicMeasure.CarrierExtension

@[expose] public section


/-! A genuine closed-ball-two carrier for the actual approximation maps.
The original half-ball construction is unchanged. Strong mesh separation
and L>=4 prove separation on the larger carrier. Coding/attractor/law
identities are proved by carrier containment and coding uniqueness. -/
noncomputable section
open Set Filter Function MeasureTheory Metric
open HarmonicMeasure.SelfSimilar
open HarmonicMeasure.SelfSimilar.SimilaritySystem
open scoped ENNReal NNReal Topology BigOperators Classical
namespace HarmonicMeasure.Approximation
variable {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [Nontrivial X] [ProperSpace X] [Fintype I]

theorem affineDilation_radius_bound (z : X) (r : NNReal) (hr : r≠0)
    (R : ℝ) (x : X) (hx : x∈Metric.closedBall 0 R) :
    dist (affineDilation z r hr x) z ≤ (r : ℝ)*R := by
  have hDist : dist (affineDilation z r hr x) z=(r : ℝ)*‖x‖ := by
    simp only [affineDilation_apply,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg r.coe_nonneg]
  rw [hDist]
  exact mul_le_mul_of_nonneg_left (by simpa only [Metric.mem_closedBall,dist_zero_right] using hx) r.coe_nonneg

theorem twice_mesh_ratio_sum_le_max (mi mj L : NNReal) (hL : (4 : NNReal) ≤ L) :
    2*((mi/L : NNReal) : ℝ)+2*((mj/L : NNReal) : ℝ) ≤ max (mi : ℝ) (mj : ℝ) := by
  have hLreal : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < L := by linarith
  have hmax : 0 ≤ max (mi : ℝ) (mj : ℝ) := mi.coe_nonneg.trans (le_max_left _ _)
  have hp := mul_le_mul_of_nonneg_right hLreal hmax
  simp only [NNReal.coe_div]
  have heq : 2*((mi : ℝ)/(L : ℝ))+2*((mj : ℝ)/(L : ℝ))=(2*(mi : ℝ)+2*(mj : ℝ))/(L : ℝ) := by ring
  rw [heq]
  apply (div_le_iff₀ hLpos).mpr
  nlinarith only [hp,le_max_left (mi : ℝ) (mj : ℝ),le_max_right (mi : ℝ) (mj : ℝ)]

def meshSystemCarrierTwo (z : I → X) (m : I → NNReal)
    (hm : ∀ i,m i≠0) (hsmall : ∀ i,m i ≤ 1) (hz : ∀ i,‖z i‖ ≤ (1/4 : ℝ))
    (hsep : ∀ i j,i≠j → max (m i : ℝ) (m j : ℝ) < dist (z i) (z j))
    (L : NNReal) (hL : (4 : NNReal) ≤ L) : SimilaritySystem I X where
  maps i := affineDilation (z i) (meshRatio m L i) (meshRatio_ne_zero m hm L hL i)
  carrier := Metric.closedBall 0 (2 : ℝ)
  compact := isCompact_closedBall _ _
  nonempty := ⟨0,by simp⟩
  into i x hx := by
    rw [Metric.mem_closedBall,dist_zero_right]
    have hb := affineDilation_radius_bound (z i) (meshRatio m L i) (meshRatio_ne_zero m hm L hL i) 2 x hx
    have ht := norm_add_le (affineDilation (z i) (meshRatio m L i) (meshRatio_ne_zero m hm L hL i) x-z i) (z i)
    rw [sub_add_cancel,←dist_eq_norm] at ht
    have hr : (meshRatio m L i : ℝ) ≤ 1/4 := by exact_mod_cast meshRatio_le_quarter m hsmall L hL i
    linarith [hz i]
  contracting i := by
    rw [affineDilation_ratio]
    exact (meshRatio_le_quarter m hsmall L hL i).trans_lt (by norm_num)
  separated := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro x ⟨u,hu,hux⟩ ⟨v,hv,hvx⟩
    have hi := affineDilation_radius_bound (z i) (meshRatio m L i) (meshRatio_ne_zero m hm L hL i) 2 u hu
    have hj := affineDilation_radius_bound (z j) (meshRatio m L j) (meshRatio_ne_zero m hm L hL j) 2 v hv
    rw [hux] at hi
    rw [hvx] at hj
    have hsum := twice_mesh_ratio_sum_le_max (m i) (m j) L hL
    have ht := dist_triangle (z i) x (z j)
    rw [dist_comm (z i) x] at ht
    change 2*(meshRatio m L i : ℝ)+2*(meshRatio m L j : ℝ) ≤ _ at hsum
    linarith [hsep i j hij]

variable (z : I → X) (m : I → NNReal)
  (hm : ∀ i,m i≠0) (hsmall : ∀ i,m i ≤ 1) (hz : ∀ i,‖z i‖ ≤ (1/4 : ℝ))
  (hsep : ∀ i j,i≠j → max (m i : ℝ) (m j : ℝ) < dist (z i) (z j))
  (L : NNReal) (hL : (4 : NNReal) ≤ L)

theorem meshSystemCarrierTwo_maps :
    (meshSystemCarrierTwo z m hm hsmall hz hsep L hL).maps=
      (meshAffineSystem z m hm hsmall hz hsep L hL).maps := rfl

theorem meshSystemCarrierTwo_ratio (i : I) :
    Dilation.ratio ((meshSystemCarrierTwo z m hm hsmall hz hsep L hL).maps i)=m i/L :=
  affineDilation_ratio (z i) (meshRatio m L i) (meshRatio_ne_zero m hm L hL i)

theorem meshSystemCarrierTwo_maps_formula (i : I) (x : X) :
    (meshSystemCarrierTwo z m hm hsmall hz hsep L hL).maps i x=
      z i+((m i/L : NNReal) : ℝ) • x := rfl

theorem meshSystemCarrierTwo_contains_ball_two :
    Metric.ball (0 : X) 2⊆(meshSystemCarrierTwo z m hm hsmall hz hsep L hL).carrier :=
  Metric.ball_subset_closedBall

theorem meshSystemCarrierTwo_coding (x : ℕ → I) :
    (meshSystemCarrierTwo z m hm hsmall hz hsep L hL).coding x=
      (meshAffineSystem z m hm hsmall hz hsep L hL).coding x := by
  have hCarrier : (meshAffineSystem z m hm hsmall hz hsep L hL).carrier⊆
      (meshSystemCarrierTwo z m hm hsmall hz hsep L hL).carrier :=
    Metric.closedBall_subset_closedBall (by norm_num : (1/2 : ℝ) ≤ 2)
  exact (coding_eq_of_carrier_extension (meshAffineSystem z m hm hsmall hz hsep L hL)
    (meshSystemCarrierTwo z m hm hsmall hz hsep L hL) rfl hCarrier x).symm

theorem meshSystemCarrierTwo_attractor :
    (meshSystemCarrierTwo z m hm hsmall hz hsep L hL).attractor=
      (meshAffineSystem z m hm hsmall hz hsep L hL).attractor := by
  have hCarrier : (meshAffineSystem z m hm hsmall hz hsep L hL).carrier⊆
      (meshSystemCarrierTwo z m hm hsmall hz hsep L hL).carrier :=
    Metric.closedBall_subset_closedBall (by norm_num : (1/2 : ℝ) ≤ 2)
  exact (attractor_eq_of_carrier_extension (meshAffineSystem z m hm hsmall hz hsep L hL)
    (meshSystemCarrierTwo z m hm hsmall hz hsep L hL) rfl hCarrier).symm

theorem meshSystemCarrierTwo_attractor_halfBall :
    (meshSystemCarrierTwo z m hm hsmall hz hsep L hL).attractor⊆Metric.ball 0 (1/2 : ℝ) := by
  rw [meshSystemCarrierTwo_attractor]
  exact meshAffineSystem_attractor_halfBall z m hm hsmall hz hsep L hL

theorem meshSystemCarrierTwo_unitBall (i : I) :
    MapsTo ((meshSystemCarrierTwo z m hm hsmall hz hsep L hL).maps i)
      (Metric.closedBall 0 (1 : ℝ)) (Metric.closedBall 0 (1 : ℝ)) := by
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  have hb := affineDilation_radius_bound (z i) (meshRatio m L i) (meshRatio_ne_zero m hm L hL i) 1 x hx
  have ht := norm_add_le (affineDilation (z i) (meshRatio m L i) (meshRatio_ne_zero m hm L hL i) x-z i) (z i)
  rw [sub_add_cancel,←dist_eq_norm] at ht
  have hr : (meshRatio m L i : ℝ) ≤ 1/4 := by exact_mod_cast meshRatio_le_quarter m hsmall L hL i
  change ‖affineDilation (z i) (meshRatio m L i) (meshRatio_ne_zero m hm L hL i) x‖ ≤ 1
  linarith [hz i]

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [MeasurableSpace I] [TopologicalSpace I] [DiscreteTopology I] [BorelSpace I]

theorem meshSystemCarrierTwo_codedMeasure (ρ : Measure (ℕ → I)) :
    (meshSystemCarrierTwo z m hm hsmall hz hsep L hL).codedMeasure ρ=
      (meshAffineSystem z m hm hsmall hz hsep L hL).codedMeasure ρ := by
  have hCodes : (meshSystemCarrierTwo z m hm hsmall hz hsep L hL).coding=
      (meshAffineSystem z m hm hsmall hz hsep L hL).coding :=
    funext (meshSystemCarrierTwo_coding z m hm hsmall hz hsep L hL)
  change ρ.map _=ρ.map _
  exact congrArg (fun f => ρ.map f) hCodes

end HarmonicMeasure.Approximation
