module

public import UniformHomotheticInnerComparison

@[expose] public section


/-! Genuine capacity and canonical-probability pullback facts for the actual
positive homothety. Reuses the proved energy/minimizer transport, including the
canonical normalization. -/

set_option autoImplicit false
noncomputable section
namespace HarmonicMeasure.Potential
open MeasureTheory Set

theorem positiveHomothety_image_inverse_image (d : ℕ) (c : Euclidean d)
    (r : NNReal) (hr : r ≠ 0) (E : Set (Euclidean d)) :
    (positiveHomothety d c r hr) '' ((positiveHomothety d c r hr).symm '' E) = E := by
  ext x
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, hzx⟩
    have hzx2 : z = x := by simpa only [Homeomorph.apply_symm_apply] using hzx
    exact hzx2 ▸ hz
  · intro hx
    exact ⟨(positiveHomothety d c r hr).symm x, ⟨x, hx, rfl⟩,
      (positiveHomothety d c r hr).apply_symm_apply x⟩

theorem inverse_positiveHomothety_capacity_ne_zero (d : ℕ) (c : Euclidean d)
    (r : NNReal) (hr : r ≠ 0) (E : Set (Euclidean d)) (hcap : newtonianCapacityOn d E ≠ 0) :
    newtonianCapacityOn d ((positiveHomothety d c r hr).symm '' E) ≠ 0 := by
  intro hzero
  have h := newtonianCapacityOn_image_positiveHomothety d c r hr ((positiveHomothety d c r hr).symm '' E)
  rw [positiveHomothety_image_inverse_image, hzero, mul_zero] at h
  exact hcap h

theorem canonicalProbability_positiveHomothety_image_apply (d : ℕ) (hd : 3 ≤ d)
    (K : Set (Euclidean d)) (hK : IsCompact K) (hcap : newtonianCapacityOn d K ≠ 0)
    (c : Euclidean d) (r : NNReal) (hr : r ≠ 0) (A : Set (Euclidean d)) (hA : MeasurableSet A) :
    (canonicalEquilibriumProbability d hd ((positiveHomothety d c r hr) '' K)
      (hK.image (positiveHomothety d c r hr).continuous)
      (by rw [newtonianCapacityOn_image_positiveHomothety d c r hr K]
          exact mul_ne_zero (pow_ne_zero _ (ENNReal.coe_ne_zero.mpr hr)) hcap) : Measure (Euclidean d))
        ((positiveHomothety d c r hr) '' A) =
      (canonicalEquilibriumProbability d hd K hK hcap : Measure (Euclidean d)) A := by
  rw [← homotheticEquilibriumProbability_eq_canonical d hd K hK hcap c r hr]
  let e := positiveHomothety d c r hr
  have hImage : MeasurableSet (e '' A) := e.measurableEmbedding.measurableSet_image.mpr hA
  rw [homotheticEquilibriumProbability, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply e.continuous.measurable hImage, preimage_image_eq _ e.injective]

end HarmonicMeasure.Potential
