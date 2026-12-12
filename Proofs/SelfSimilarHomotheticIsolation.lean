module

public import PositiveHomothety
public import HarmonicMeasure.SelfSimilarCylinders

@[expose] public section


/-! Actual isolated homothetic word cylinders. We reuse the proved word
homothety formula and the exact attractor/carrier-cylinder intersection.
The open radius-two ball lies in the true carrier, so every word cylinder
has the required geometric isolation from every other branch. -/
noncomputable section
open Set MeasureTheory Metric
open HarmonicMeasure.SelfSimilar
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Potential
variable {I : Type*} [Fintype I]
variable (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))

/- The following proof reuses the accepted Annular.wordMap_homothety proof
from AnnularHomothety.lean, SHA256 ea4b29eaffa4e3e091748f3463d4dd29a2f78d40f8fa6e9c3d8c3bcf434bd4ad. The minimal import closure avoids
that module's unrelated historical NewtonianDilation declaration collision. -/
omit [NeZero d] in
theorem selfSimilar_word_homothety
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (w : List I) (y : Euclidean d) :
    S.wordMap w y=S.wordMap w 0+(S.wordRatio w : ℝ) • y := by
  induction w generalizing y with
  | nil => simp [SimilaritySystem.wordMap,SimilaritySystem.wordRatio]
  | cons i w ih =>
    change S.wordMap w (S.maps i y)=S.wordMap w (S.maps i 0)+(S.wordRatio (i::w) : ℝ) • y
    rw [ih (S.maps i y),ih (S.maps i 0),hHom i y]
    simp [SimilaritySystem.wordRatio,smul_add,smul_smul,mul_comm,add_assoc]

theorem selfSimilar_wordRatio_ne_zero (w : List I) : S.wordRatio w≠0 := by
  rw [←S.wordMap_ratio]
  exact ne_of_gt (Dilation.ratio_pos (S.wordMap w))

omit [NeZero d] in
theorem selfSimilar_wordMap_eq_positiveHomothety
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (w : List I) (hr : S.wordRatio w≠0) :
    (S.wordMap w : Euclidean d→Euclidean d)=
      (positiveHomothety d (S.wordMap w 0) (S.wordRatio w) hr : Euclidean d→Euclidean d) := by
  funext y
  rw [selfSimilar_word_homothety d S hHom,positiveHomothety_apply]

theorem selfSimilar_attractorCylinder_eq_homothetic_image
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (w : List I) (hr : S.wordRatio w≠0) :
    S.attractorCylinder w=(positiveHomothety d (S.wordMap w 0) (S.wordRatio w) hr) '' S.attractor := by
  change (S.wordMap w : Euclidean d→Euclidean d) '' S.attractor=_
  exact congrArg (fun f : Euclidean d→Euclidean d => f '' S.attractor)
    (selfSimilar_wordMap_eq_positiveHomothety d S hHom w hr)

theorem selfSimilar_attractor_local_homothetic_isolation
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier) (w : List I)
    (hr : S.wordRatio w≠0) :
    S.attractor∩ball (S.wordMap w 0) (2*(S.wordRatio w : ℝ))⊆
      (positiveHomothety d (S.wordMap w 0) (S.wordRatio w) hr) '' S.attractor := by
  let r := S.wordRatio w
  let c := S.wordMap w 0
  let e := positiveHomothety d c r hr
  have hrp : 0<(r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)
  rintro x ⟨hx,hball⟩
  let y := e.symm x
  have hex : e y=x := e.apply_symm_apply x
  have hdist : dist x c=(r : ℝ)*‖y‖ := by
    calc
      _ = dist (e y) c := congrArg (fun z=>dist z c) hex.symm
      _ = (r : ℝ)*‖y‖ := by
        rw [dist_eq_norm,show e y-c=(r : ℝ) • y by
          dsimp only [e];rw [positiveHomothety_apply];abel,
          norm_smul,Real.norm_of_nonneg r.coe_nonneg]
  have hyn : ‖y‖<2 := by
    have hb : dist x c<2*(r : ℝ) := hball
    rw [hdist] at hb
    nlinarith
  have hy : y∈S.carrier := hB (mem_ball_zero_iff.mpr hyn)
  rw [←selfSimilar_attractorCylinder_eq_homothetic_image d S hHom w hr]
  rw [←S.attractor_inter_cylinderSet]
  refine ⟨hx,y,hy,?_⟩
  rw [selfSimilar_wordMap_eq_positiveHomothety d S hHom w hr]
  exact hex

end HarmonicMeasure.Potential
