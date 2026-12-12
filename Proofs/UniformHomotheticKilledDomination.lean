module

public import UniformHomotheticKilledLower
public import BrownianScaledKilledDomination

@[expose] public section


/-! Actual full/killed landing-law comparison with one constant for every
homothetic copy of a fixed compact nonpolar target, every containing compact
set isolated from that copy by its surrounding ball, and every Borel subset.
All lower-hit inputs of the generic stopping lemma are discharged here.
-/

noncomputable section
open Set Filter MeasureTheory Metric
open HarmonicMeasure.Potential HarmonicMeasure.Reduction
open scoped Topology ENNReal NNReal Classical

namespace HarmonicMeasure.Heat

theorem exists_uniform_homothetic_killed_domination (d : ℕ) (hd : 3≤d)
    (K : Set (Ambient d)) (hK : IsCompact K)
    (hHalf : K⊆closedBall (0 : Ambient d) (1/2)) (hcap : newtonianCapacityOn d K≠0) :
    ∃ B : ℝ,1≤B ∧ ∀ (c : Ambient d) (r : NNReal) (hr : r≠0),
      let L := (positiveHomothety d c r hr) '' K
      ∀ (E : Set (Ambient d)) (hE : IsCompact E),L⊆E → E∩ball c (2*(r : ℝ))⊆L →
      ∀ (A : Set (Ambient d)), MeasurableSet A → A⊆L → ∀ x∈sphere c (r : ℝ),
        hittingProbability d (ball c (2*(r : ℝ))∩Lᶜ)
          (isOpen_ball.inter (hK.image (positiveHomothety d c r hr).continuous).isClosed.isOpen_compl) A x ≤
            hittingProbability d Eᶜ hE.isClosed.isOpen_compl A x ∧
        hittingProbability d Eᶜ hE.isClosed.isOpen_compl A x ≤
          B*hittingProbability d (ball c (2*(r : ℝ))∩Lᶜ)
            (isOpen_ball.inter (hK.image (positiveHomothety d c r hr).continuous).isClosed.isOpen_compl) A x := by
  obtain ⟨η,hη,hη1,hηbound⟩ := exists_uniform_homothetic_killed_lower d hd K hK hHalf hcap
  obtain ⟨B,hB,hDom⟩ := exists_brownian_scaled_killed_domination_constant d hd η hη hη1
  refine ⟨B,hB,?_⟩
  intro c r hr
  dsimp only
  let e := positiveHomothety d c r hr
  let L := e '' K
  have hrp : 0<(r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)
  have hHalfL : L⊆closedBall c ((r : ℝ)/2) := by
    rintro z ⟨y,hy,rfl⟩
    apply mem_closedBall.mpr
    rw [dist_eq_norm,positiveHomothety_apply,show c+(r : ℝ)•y-c=(r : ℝ)•y by abel,
      norm_smul,Real.norm_of_nonneg r.coe_nonneg]
    have hn := mem_closedBall_zero_iff.mp (hHalf hy)
    nlinarith
  exact hDom c r hrp L (hK.image e.continuous) hHalfL (hηbound c r hr)

end HarmonicMeasure.Heat
