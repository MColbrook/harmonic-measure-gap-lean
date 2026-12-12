module

public import SphereCapacityScaling
public import BrownianKilledLowerScale

@[expose] public section


/-! A genuinely word-independent killed-hit probability for every positive
homothetic image of one fixed nonpolar compact target. Exact capacity
scaling cancels both radius factors. No Brownian scaling law is assumed.
-/

noncomputable section
open Set Filter MeasureTheory Metric
open HarmonicMeasure.Potential HarmonicMeasure.Reduction
open scoped Topology ENNReal NNReal Classical

namespace HarmonicMeasure.Heat

theorem exists_uniform_homothetic_killed_lower (d : ℕ) (hd : 3≤d)
    (K : Set (Ambient d)) (hK : IsCompact K)
    (hHalf : K⊆closedBall (0 : Ambient d) (1/2)) (hcap : newtonianCapacityOn d K≠0) :
    ∃ η : ℝ,0<η ∧ η≤1 ∧ ∀ (c : Ambient d) (r : NNReal) (hr : r≠0),
      let L := (positiveHomothety d c r hr) '' K
      ∀ x∈sphere c (r : ℝ),η≤hittingProbability d (ball c (2*(r : ℝ))∩Lᶜ)
        (isOpen_ball.inter (hK.image (positiveHomothety d c r hr).continuous).isClosed.isOpen_compl) L x := by
  obtain ⟨C,hC,hLower⟩ := exists_brownian_killed_scaledSphere_capacity_lower d hd
  let gap := (newtonianSphereLevel d 1*newtonianCapacityOn d K).toReal-
    (newtonianSphereLevel d (3/2)*newtonianCapacityOn d K).toReal
  have hgap : 0<gap := newtonianSphereLevel_capacity_gap_pos d hd K hK hcap
  have hCp : 0<C := by linarith
  refine ⟨min (1/2) (gap/C),lt_min (by norm_num) (div_pos hgap hCp),
    (min_le_left _ _).trans (by norm_num),?_⟩
  intro c r hr
  let e := positiveHomothety d c r hr
  let L := e '' K
  have hL : IsCompact L := hK.image e.continuous
  have hrp : 0<(r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)
  have hHalfL : L⊆closedBall c ((r : ℝ)/2) := by
    rintro z ⟨y,hy,rfl⟩
    apply mem_closedBall.mpr
    rw [dist_eq_norm,positiveHomothety_apply,show c+(r : ℝ)•y-c=(r : ℝ)•y by abel,
      norm_smul,Real.norm_of_nonneg r.coe_nonneg]
    have hn := mem_closedBall_zero_iff.mp (hHalf hy)
    nlinarith
  dsimp only
  intro x hx
  have hh := hLower c r hrp L hL hHalfL x hx
  have hS : newtonianSphereLevel d (r : ℝ)*newtonianCapacityOn d L=
      newtonianSphereLevel d 1*newtonianCapacityOn d K := by
    simpa only [one_mul] using newtonianSphereLevel_scaled_capacity d c r hr 1 (by norm_num) K
  have hM : newtonianSphereLevel d (3*(r : ℝ)/2)*newtonianCapacityOn d L=
      newtonianSphereLevel d (3/2)*newtonianCapacityOn d K := by
    simpa only [show (3/2 : ℝ)*(r : ℝ)=3*(r : ℝ)/2 by ring] using
      newtonianSphereLevel_scaled_capacity d c r hr (3/2) (by norm_num) K
  rw [hS,hM] at hh
  exact (min_le_right _ _).trans hh

end HarmonicMeasure.Heat
