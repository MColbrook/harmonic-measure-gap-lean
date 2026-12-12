module

public import HarmonicMeasure.SelfSimilarCoding
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise

@[expose] public section


/-! Literal translated scalar contractions x |-> z+r*x, with a genuine
compact ball carrier. The carrier and separation conclusions below are derived
from the displayed centre/radius inequalities, rather than supplied as an
abstract similarity-system or attractor hypothesis. -/
noncomputable section
open Set Function Metric
open scoped NNReal
namespace HarmonicMeasure.Approximation
variable {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def affineDilation (z : X) (r : NNReal) (hr : r≠0) : X →ᵈ X :=
  Dilation.mkOfNNDistEq (fun x => z+(r : ℝ) • x) ⟨r,hr,fun x y => NNReal.eq (by
    simp only [coe_nndist,NNReal.coe_mul,dist_eq_norm,add_sub_add_left_eq_sub,
      ← smul_sub]
    exact norm_smul_of_nonneg r.property (x-y))⟩

@[simp] theorem affineDilation_apply (z : X) (r : NNReal) (hr : r≠0) (x : X) :
    affineDilation z r hr x=z+(r : ℝ) • x := rfl

@[simp] theorem affineDilation_ratio [Nontrivial X] (z : X) (r : NNReal) (hr : r≠0) :
    Dilation.ratio (affineDilation z r hr)=r := by
  obtain ⟨x,y,hxy⟩ := exists_pair_ne X
  symm
  apply Dilation.ratio_unique_of_dist_ne_zero (dist_ne_zero.mpr hxy)
  simp only [affineDilation_apply,dist_eq_norm,add_sub_add_left_eq_sub,
    ← smul_sub]
  exact norm_smul_of_nonneg r.property (x-y)

 theorem affineDilation_ball_bound (z : X) (r : NNReal) (hr : r≠0)
    {x : X} (hx : x∈Metric.closedBall (0 : X) (1/2 : ℝ)) :
    dist (affineDilation z r hr x) z≤(r : ℝ)/2 := by
  simp only [mem_closedBall,dist_zero_right] at hx
  simp only [affineDilation_apply,dist_eq_norm,add_sub_cancel_left,
    ]
  rw [norm_smul_of_nonneg (show 0≤(r : ℝ) from r.property)]
  calc
    (r : ℝ)*‖x‖≤(r : ℝ)*(1/2) := mul_le_mul_of_nonneg_left hx r.property
    _=(r : ℝ)/2 := by ring

/-- The actual maps and the actual compact carrier define a similarity system.
All inequalities retain their strictness: the ratios are nonzero and the
closed first-generation images are disjoint. -/
def affineSystem [Nontrivial X] [ProperSpace X] [Fintype I] (z : I → X) (r : I → NNReal) (hr : ∀ i,r i≠0)
    (hz : ∀ i,‖z i‖≤(1/4 : ℝ)) (hsmall : ∀ i,r i≤1/4)
    (hsep : ∀ i j,i≠j → ((r i : ℝ)+(r j : ℝ))/2<dist (z i) (z j)) :
    HarmonicMeasure.SelfSimilar.SimilaritySystem I X where
  maps i := affineDilation (z i) (r i) (hr i)
  carrier := Metric.closedBall 0 (1/2 : ℝ)
  compact := isCompact_closedBall _ _
  nonempty := ⟨0,by simp⟩
  into i x hx := by
    rw [mem_closedBall,dist_zero_right]
    have hb := affineDilation_ball_bound (z i) (r i) (hr i) hx
    have ht := norm_add_le (affineDilation (z i) (r i) (hr i) x-z i) (z i)
    have hri : (r i : ℝ)≤1/4 := by exact_mod_cast hsmall i
    rw [dist_eq_norm] at hb
    have heq : affineDilation (z i) (r i) (hr i) x-z i+z i=
        affineDilation (z i) (r i) (hr i) x := sub_add_cancel _ _
    rw [heq] at ht
    linarith [hz i]
  contracting i := by
    rw [affineDilation_ratio]
    exact (hsmall i).trans_lt (by norm_num)
  separated := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro x ⟨u,hu,hux⟩ ⟨v,hv,hvx⟩
    have hui := affineDilation_ball_bound (z i) (r i) (hr i) hu
    have hvj := affineDilation_ball_bound (z j) (r j) (hr j) hv
    rw [hux] at hui
    rw [hvx] at hvj
    have ht := dist_triangle (z i) x (z j)
    rw [dist_comm (z i) x] at ht
    linarith [hsep i j hij]

@[simp] theorem affineSystem_ratio [Nontrivial X] [ProperSpace X] [Fintype I] (z : I → X) (r : I → NNReal) hr hz hsmall hsep
    (i : I) : Dilation.ratio ((affineSystem z r hr hz hsmall hsep).maps i)=r i :=
  affineDilation_ratio (z i) (r i) (hr i)

 theorem affineSystem_attractor_subset_carrier [Nontrivial X] [ProperSpace X] [Fintype I]
    (z : I → X) (r : I → NNReal) hr hz hsmall hsep :
    (affineSystem z r hr hz hsmall hsep).attractor⊆Metric.closedBall 0 (1/2 : ℝ) := by
  rintro x ⟨code,rfl⟩
  exact (affineSystem z r hr hz hsmall hsep).coding_mem_carrier code

 theorem affineSystem_piece_ball [Nontrivial X] [ProperSpace X] [Fintype I]
    (z : I → X) (r : I → NNReal) hr hz hsmall hsep (i : I) :
    (affineSystem z r hr hz hsmall hsep).maps i ''
      (affineSystem z r hr hz hsmall hsep).attractor⊆
        Metric.closedBall (z i) ((r i : ℝ)/2) := by
  rintro x ⟨u,hu,rfl⟩
  exact affineDilation_ball_bound (z i) (r i) (hr i)
    (affineSystem_attractor_subset_carrier z r hr hz hsmall hsep hu)

/-- The attractor is in the open half-unit ball, as stated in the paper. -/
 theorem affineSystem_attractor_subset_halfBall [Nontrivial X] [ProperSpace X] [Fintype I]
    (z : I → X) (r : I → NNReal) hr hz hsmall hsep :
    (affineSystem z r hr hz hsmall hsep).attractor⊆Metric.ball 0 (1/2 : ℝ) := by
  let S := affineSystem z r hr hz hsmall hsep
  rintro x ⟨code,rfl⟩
  have hfirst := S.coding_mem code 1
  have hpiece : S.coding code∈S.maps (code 0) '' S.carrier := by
    simpa [HarmonicMeasure.SelfSimilar.SimilaritySystem.cylinderSet,
      HarmonicMeasure.SelfSimilar.SimilaritySystem.wordMap,PiNat.res] using hfirst
  obtain ⟨u,hu,hux⟩ := hpiece
  let i := code 0
  have hb : dist (S.coding code) (z i)≤(r i : ℝ)/2 := by
    have hb' := affineDilation_ball_bound (z i) (r i) (hr i) hu
    rw [show affineDilation (z i) (r i) (hr i) u=S.coding code from hux] at hb'
    exact hb'
  have ht := norm_add_le (S.coding code-z i) (z i)
  rw [sub_add_cancel,← dist_eq_norm] at ht
  have hri : (r i : ℝ)≤1/4 := by exact_mod_cast hsmall i
  rw [mem_ball,dist_zero_right]
  linarith [hz i]

end HarmonicMeasure.Approximation
