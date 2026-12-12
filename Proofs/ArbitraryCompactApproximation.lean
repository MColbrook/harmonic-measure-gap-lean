module

public import NormalizedApproximationScaling
public import HomothetyDimensionNormalization
public import HarmonicMeasure.NormalizedApproximationTheorem

@[expose] public section


/-! Full arbitrary-compact-set approximation: an actual normalization is
chosen from the given compact nonpolar E; the proved normalized existence
theorem is applied; one fixed inverse dilation recovers E itself and all
literal sequence conclusions. No approximation, energy/weak limit, dimension
or image-identity conclusion is an assumption of the final theorem. -/
noncomputable section
open Filter Set Function MeasureTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Potential

theorem positiveHomothety_inverse_comp (d : ℕ) (a : NNReal) (ha : a≠0) (x : Euclidean d) :
    positiveHomothety d 0 a⁻¹ (inv_ne_zero ha) (positiveHomothety d 0 a ha x)=x := by
  simp only [positiveHomothety_apply, zero_add, NNReal.coe_inv, smul_smul,
    inv_mul_cancel₀ (NNReal.coe_ne_zero.mpr ha), one_smul]

theorem positiveHomothety_inverse_image_image (d : ℕ) (a : NNReal) (ha : a≠0)
    (E : Set (Euclidean d)) :
    (positiveHomothety d 0 a⁻¹ (inv_ne_zero ha)) '' ((positiveHomothety d 0 a ha) '' E)=E := by
  ext x
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    simpa only [positiveHomothety_inverse_comp] using hz
  · intro hx
    exact ⟨positiveHomothety d 0 a ha x, ⟨x, hx, rfl⟩,
      positiveHomothety_inverse_comp d a ha x⟩

end HarmonicMeasure.Potential
namespace HarmonicMeasure.Approximation

theorem exists_selfSimilar_approximation (d : ℕ) [NeZero d] (hd : 3 ≤ d)
    (E : Set (GridSpace d)) (hE : IsCompact E) (hcapE : newtonianCapacityOn d E≠0)
    (A : ℕ → ℝ) (hA : ∀ j, 2 ≤ A j) :
    Nonempty (SelfSimilarApproximation d hd E hE hcapE A
      (HarmonicMeasure.upperHausdorffDim
        (canonicalEquilibriumProbability d hd E hE hcapE : Measure (GridSpace d))).toReal) := by
  obtain ⟨a, ha, hcapF, hQuarter, hDim⟩ := exists_quarter_ball_normalization d hd E hE hcapE
  let e := positiveHomothety d 0 a ha
  let F : Set (GridSpace d) := e '' E
  have hF : IsCompact F := hE.image e.continuous
  have hcapFn : newtonianCapacityOn d F≠0 := hcapF
  have hz : ∀ x∈F, ‖x‖ ≤ (1/4 : ℝ) :=
    fun x hx => mem_closedBall_zero_iff.mp (hQuarter hx)
  let αF : ℝ := (HarmonicMeasure.upperHausdorffDim
    (canonicalEquilibriumProbability d hd F hF hcapFn : Measure (GridSpace d))).toReal
  let αE : ℝ := (HarmonicMeasure.upperHausdorffDim
    (canonicalEquilibriumProbability d hd E hE hcapE : Measure (GridSpace d))).toReal
  obtain ⟨D⟩ := exists_normalized_selfSimilar_approximation d hd F hF hcapFn hz A hA
  let G := NormalizedSelfSimilarApproximation.positiveScale hd F hF hcapFn A αF D a⁻¹ (inv_ne_zero ha)
  have hRecover : (positiveHomothety d 0 a⁻¹ (inv_ne_zero ha)) '' F=E :=
    positiveHomothety_inverse_image_image d a ha E
  have hTarget : αF=αE := congrArg ENNReal.toReal hDim
  exact ⟨SelfSimilarApproximation.congr_source_target hd _ E _ hE _ hcapE A αF αE
    hRecover hTarget G⟩

theorem SelfSimilarApproximation.canonical_dimension_liminf
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) (E : Set (GridSpace d))
    (hE : IsCompact E) (hcapE : newtonianCapacityOn d E≠0) (A : ℕ → ℝ)
    (D : SelfSimilarApproximation d hd E hE hcapE A
      (HarmonicMeasure.upperHausdorffDim
        (canonicalEquilibriumProbability d hd E hE hcapE : Measure (GridSpace d))).toReal) :
    HarmonicMeasure.upperHausdorffDim (canonicalEquilibriumProbability d hd E hE hcapE :
      Measure (GridSpace d)) ≤ liminf (fun j => (D.dimension j : ENNReal)) atTop := by
  have h := D.dimension_liminf_ennreal
  simpa only [ENNReal.ofReal_toReal (HarmonicMeasure.upperHausdorffDim_euclidean_ne_top d
    (canonicalEquilibriumProbability d hd E hE hcapE : Measure (GridSpace d)))] using h

theorem SelfSimilarApproximation.card_pos {d : ℕ} [NeZero d] (hd : 3 ≤ d)
    (E : Set (GridSpace d)) (hE : IsCompact E) (hcapE : newtonianCapacityOn d E≠0)
    (A : ℕ → ℝ) (target : ℝ) (D : SelfSimilarApproximation d hd E hE hcapE A target) (j : ℕ) :
    0 < D.card j := by
  obtain ⟨x, code, hcode⟩ := nonempty_of_newtonianCapacityOn_ne_zero d (D.system j).attractor (D.nonpolar j)
  exact (Nat.zero_le (code 0).val).trans_lt (code 0).isLt

end HarmonicMeasure.Approximation
