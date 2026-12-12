module

public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic

@[expose] public section


/-! Actual relative compactness from local derivative bounds.
Arzela-Ascoli is applied to literal restrictions, and equicontinuity is
proved by the local mean-value inequality on the given open neighborhood. -/
noncomputable section
open Filter Set Metric
open scoped Topology BoundedContinuousFunction
namespace HarmonicMeasure.Annular

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def compactRestriction (K : Set E) (hK : IsCompact K) (f : E → F)
    (hf : ContinuousOn f K) : K →ᵇ F := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact BoundedContinuousFunction.mkOfCompact
    ⟨fun x => f x,continuousOn_iff_continuous_domRestrict.mp hf⟩

@[simp] theorem compactRestriction_apply (K : Set E) (hK : IsCompact K) (f : E → F)
    (hf : ContinuousOn f K) (x : K) : compactRestriction K hK f hf x=f x := rfl

theorem local_fderiv_bound_equicontinuous (f : ι → E → F) (U K : Set E)
    (hU : IsOpen U) (hKU : K⊆U) (hf : ∀ i,DifferentiableOn ℝ (f i) U)
    (L : ℝ) (hL : 0≤L) (hD : ∀ i x,x∈U → ‖fderiv ℝ (f i) x‖≤L) :
    Equicontinuous (fun i (x : K) => f i x) := by
  intro x
  apply Metric.equicontinuousAt_iff.mpr
  intro ε hε
  obtain ⟨r,hr,hrU⟩ := Metric.isOpen_iff.mp hU (x : E) (hKU x.property)
  have hLp : 0<L+1 := by linarith
  refine ⟨min r (ε/(L+1)),lt_min hr (div_pos hε hLp),?_⟩
  intro y hy i
  have hyr : dist (y : E) (x : E)<r := hy.trans_le (min_le_left _ _)
  have hye : dist (y : E) (x : E)<ε/(L+1) := hy.trans_le (min_le_right _ _)
  have hxy : ‖f i y-f i x‖≤L*‖(y : E)-(x : E)‖ :=
    (convex_ball (x : E) r).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => ((hf i) z (hrU hz)).differentiableAt
        (hU.mem_nhds (hrU hz)))
      (fun z hz => hD i z (hrU hz)) (mem_ball_self hr) hyr
  have hεmul := (lt_div_iff₀ hLp).mp hye
  have hdist : L*dist (y : E) (x : E)<ε := by nlinarith [dist_nonneg (x := (y : E)) (y := (x : E))]
  rw [dist_comm,dist_eq_norm]
  exact hxy.trans_lt (by simpa only [dist_eq_norm] using hdist)

theorem restricted_family_compact_closure [ProperSpace F] (f : ι → E → F)
    (U K : Set E) (hU : IsOpen U) (hK : IsCompact K) (hKU : K⊆U)
    (hf : ∀ i,DifferentiableOn ℝ (f i) U)
    (L M : ℝ) (hL : 0≤L) (hD : ∀ i x,x∈U → ‖fderiv ℝ (f i) x‖≤L)
    (hM : ∀ i x,x∈K → ‖f i x‖≤M) :
    IsCompact (closure (range (fun i => compactRestriction K hK (f i)
      ((hf i).continuousOn.mono hKU)))) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let T (i : ι) := compactRestriction K hK (f i) ((hf i).continuousOn.mono hKU)
  have hEq : Equicontinuous (fun i (x : K) => T i x) :=
    local_fderiv_bound_equicontinuous f U K hU hKU hf L hL hD
  have hRange : Equicontinuous ((↑) : range T → K → F) := by
    intro x
    apply Metric.equicontinuousAt_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,hδT⟩ := Metric.equicontinuousAt_iff.mp (hEq x) ε hε
    refine ⟨δ,hδ,?_⟩
    intro y hy t
    obtain ⟨i,hi⟩ := t.property
    simpa only [←hi] using hδT y hy i
  apply BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : F) M)
    (isCompact_closedBall _ _) (range T) ?_ hRange
  intro t x ht
  obtain ⟨i,rfl⟩ := ht
  simpa only [T,compactRestriction_apply,mem_closedBall,dist_zero_right] using hM i x x.property

end HarmonicMeasure.Annular
