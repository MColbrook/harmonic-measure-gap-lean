module

public import SelfSimilarHomotheticIsolation
public import PrefixErrorScale

@[expose] public section


/-! The actual word-carrier isolation at the paper's enlarged radius. The proof
uses the exact attractor/carrier-cylinder intersection, so no desired local
isolation is supplied as a field or assumption. Word order is unchanged. -/

set_option autoImplicit false
noncomputable section
namespace HarmonicMeasure.Potential
open HarmonicMeasure.SelfSimilar Set Metric
variable {I : Type*} [Fintype I]

theorem selfSimilar_attractor_large_homothetic_isolation
    (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))
    (hHom : ∀ i y, S.maps i y = S.maps i 0 + (Dilation.ratio (S.maps i) : ℝ) • y)
    (T : ℝ) (hB : ball (0 : Euclidean d) T ⊆ S.carrier)
    (w : List I) (hr : S.wordRatio w ≠ 0) :
    S.attractor ∩ ball (S.wordMap w 0) (T * (S.wordRatio w : ℝ)) ⊆
      (positiveHomothety d (S.wordMap w 0) (S.wordRatio w) hr) '' S.attractor := by
  let r := S.wordRatio w
  let c := S.wordMap w 0
  let e := positiveHomothety d c r hr
  have hrp : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)
  rintro x ⟨hx, hball⟩
  let y := e.symm x
  have hex : e y = x := e.apply_symm_apply x
  have hdist : dist x c = (r : ℝ) * ‖y‖ := by
    calc
      _ = dist (e y) c := congrArg (fun z => dist z c) hex.symm
      _ = (r : ℝ) * ‖y‖ := by
        rw [dist_eq_norm, show e y - c = (r : ℝ) • y by
          dsimp only [e]; rw [positiveHomothety_apply]; abel,
          norm_smul, Real.norm_of_nonneg r.coe_nonneg]
  have hyn : ‖y‖ < T := by
    have hb : dist x c < T * (r : ℝ) := hball
    rw [hdist] at hb
    nlinarith
  have hy : y ∈ S.carrier := hB (mem_ball_zero_iff.mpr hyn)
  rw [← selfSimilar_attractorCylinder_eq_homothetic_image d S hHom w hr]
  rw [← S.attractor_inter_cylinderSet]
  refine ⟨hx, y, hy, ?_⟩
  rw [selfSimilar_wordMap_eq_positiveHomothety d S hHom w hr]
  exact hex

theorem selfSimilar_attractor_one_third_isolation
    (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))
    (hHom : ∀ i y, S.maps i y = S.maps i 0 + (Dilation.ratio (S.maps i) : ℝ) • y)
    (L : ℝ) (hL : 64 < L) (hB : ball (0 : Euclidean d) L ⊆ S.carrier)
    (w : List I) (hr : S.wordRatio w ≠ 0) :
    S.attractor ∩ ball (S.wordMap w 0) (L ^ (2 / 3 : ℝ) * (S.wordRatio w : ℝ)) ⊆
      (positiveHomothety d (S.wordMap w 0) (S.wordRatio w) hr) '' S.attractor := by
  have hT : L ^ (2 / 3 : ℝ) ≤ L := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by linarith : 1 ≤ L) (by norm_num : (2 / 3 : ℝ) ≤ 1)
  exact selfSimilar_attractor_large_homothetic_isolation d S hHom _
    ((ball_subset_ball hT).trans hB) w hr

end HarmonicMeasure.Potential
