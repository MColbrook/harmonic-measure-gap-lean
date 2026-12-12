module

public import CanonicalOneThirdComparison
public import CanonicalHomothetyPullback

@[expose] public section


/-! Quantitative canonical-law comparison for an actual isolated homothetic
copy. The entire exterior source is pulled back by the actual homeomorphism;
capacity positivity and every probability transport identity are proved. -/

set_option autoImplicit false
noncomputable section
open scoped ENNReal
namespace HarmonicMeasure.Heat
open HarmonicMeasure.Potential HarmonicMeasure.Reduction
open MeasureTheory Set Metric

private theorem canonicalProbability_eq_of_set_eq (d : ℕ) (hd : 3 ≤ d)
    {F E : Set (Ambient d)} {hF : IsCompact F} {hE : IsCompact E}
    {hFcap : newtonianCapacityOn d F ≠ 0} {hEcap : newtonianCapacityOn d E ≠ 0}
    (hFE : F = E) :
    canonicalEquilibriumProbability d hd F hF hFcap = canonicalEquilibriumProbability d hd E hE hEcap := by
  cases hFE
  rfl

theorem exists_uniform_homothetic_near_one_comparison (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ L₀ : ℝ, 64 < L₀ ∧
      ∀ (L : ℝ), L₀ ≤ L →
      let ε := C * (L ^ (-1 / 3 : ℝ) + L ^ (-((d - 2 : ℕ) : ℝ) / 3))
      0 ≤ ε ∧ ε < 1 ∧
      ∀ (K : Set (Ambient d)) (hK : IsCompact K),
        K ⊆ closedBall (0 : Ambient d) (1 / 2) →
        ∀ (hcap : newtonianCapacityOn d K ≠ 0),
        ∀ (c : Ambient d) (r : NNReal) (hr : r ≠ 0),
        let e := positiveHomothety d c r hr
        ∀ (E : Set (Ambient d)) (hE : IsCompact E) (hEcap : newtonianCapacityOn d E ≠ 0),
        e '' K ⊆ E → E ∩ ball c (L ^ (2 / 3 : ℝ) * (r : ℝ)) ⊆ e '' K →
        ∀ (A : Set (Ambient d)), MeasurableSet A → A ⊆ K →
          ENNReal.ofReal (1 - ε) * (canonicalEquilibriumProbability d hd K hK hcap : Measure (Ambient d)) A *
            (canonicalEquilibriumProbability d hd E hE hEcap : Measure (Ambient d)) (e '' K) ≤
              (canonicalEquilibriumProbability d hd E hE hEcap : Measure (Ambient d)) (e '' A) ∧
          (canonicalEquilibriumProbability d hd E hE hEcap : Measure (Ambient d)) (e '' A) ≤
            ENNReal.ofReal (1 + ε) * (canonicalEquilibriumProbability d hd K hK hcap : Measure (Ambient d)) A *
              (canonicalEquilibriumProbability d hd E hE hEcap : Measure (Ambient d)) (e '' K) := by
  obtain ⟨C, hC, L₀, hL₀, hUnit⟩ := exists_uniform_one_third_canonical_comparison d hd
  refine ⟨C, hC, L₀, hL₀, ?_⟩
  intro L hL
  obtain ⟨hε0, hε1, hU⟩ := hUnit L hL
  refine ⟨hε0, hε1, ?_⟩
  intro K hK hHalf hcap c r hr
  dsimp only
  intro E hE hEcap hKE hLocal A hA hAK
  let e := positiveHomothety d c r hr
  let F := e.symm '' E
  have hF : IsCompact F := hE.image e.symm.continuous
  have hFcap : newtonianCapacityOn d F ≠ 0 := inverse_positiveHomothety_capacity_ne_zero d c r hr E hEcap
  have hImageF : e '' F = E := positiveHomothety_image_inverse_image d c r hr E
  have hKF : K ⊆ F := by
    intro z hz
    exact ⟨e z, hKE ⟨z, hz, rfl⟩, e.symm_apply_apply z⟩
  have hrp : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)
  have hLocalF : F ∩ ball (0 : Ambient d) (L ^ (2 / 3 : ℝ)) ⊆ K := by
    rintro z ⟨⟨y, hy, hzy⟩, hzB⟩
    have hez : e z = y := by rw [← hzy, e.apply_symm_apply]
    have hzE : e z ∈ E := hez.symm ▸ hy
    have hzImage : e z ∈ e '' K := by
      apply hLocal
      refine ⟨hzE, ?_⟩
      apply mem_ball.mpr
      rw [dist_eq_norm, positiveHomothety_apply,
        show c + (r : ℝ) • z - c = (r : ℝ) • z by abel,
        norm_smul, Real.norm_of_nonneg r.coe_nonneg]
      have hn := mem_ball_zero_iff.mp hzB
      nlinarith
    obtain ⟨u, hu, huz⟩ := hzImage
    exact (e.injective huz) ▸ hu
  have hProb (B : Set (Ambient d)) (hB : MeasurableSet B) :
      (canonicalEquilibriumProbability d hd F hF hFcap : Measure (Ambient d)) B =
        (canonicalEquilibriumProbability d hd E hE hEcap : Measure (Ambient d)) (e '' B) := by
    have hp := canonicalProbability_positiveHomothety_image_apply d hd F hF hFcap c r hr B hB
    have hEq : canonicalEquilibriumProbability d hd (e '' F) (hF.image e.continuous)
        (by rw [newtonianCapacityOn_image_positiveHomothety d c r hr F]
            exact mul_ne_zero (pow_ne_zero _ (ENNReal.coe_ne_zero.mpr hr)) hFcap) =
        canonicalEquilibriumProbability d hd E hE hEcap := canonicalProbability_eq_of_set_eq d hd hImageF
    rw [hEq] at hp
    exact hp.symm
  have hp := hU K hK hHalf hcap F hF hFcap hKF hLocalF A hA hAK
  rw [hProb A hA, hProb K hK.isClosed.measurableSet] at hp
  exact hp

end HarmonicMeasure.Heat
