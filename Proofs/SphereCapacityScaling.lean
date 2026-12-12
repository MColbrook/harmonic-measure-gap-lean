module

public import PositiveHomothety
public import TranslatedUniformSphere

@[expose] public section


/-! Exact cancellation of similarity scaling in the surrounding-sphere
capacity coefficient, and a strictly positive inner/outer coefficient gap.
These are consequences of the actual normalized capacity and its proved
similarity law, retaining all zero-capacity cases in the scaling identity.
-/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical

namespace HarmonicMeasure.Potential

theorem newtonianSphereLevel_scaled_capacity (d : ℕ) (c : Euclidean d)
    (r : NNReal) (hr : r≠0) (a : ℝ) (ha : 0<a) (K : Set (Euclidean d)) :
    newtonianSphereLevel d (a*(r : ℝ))*
      newtonianCapacityOn d ((positiveHomothety d c r hr) '' K)=
        newtonianSphereLevel d a*newtonianCapacityOn d K := by
  have hr0 : (r : ENNReal)^(d-2)≠0 := pow_ne_zero _ (ENNReal.coe_ne_zero.mpr hr)
  have hrt : (r : ENNReal)^(d-2)≠⊤ := by finiteness
  rw [newtonianCapacityOn_image_positiveHomothety d c r hr K]
  unfold newtonianSphereLevel
  rw [ENNReal.ofReal_mul ha.le,ENNReal.ofReal_coe_nnreal,mul_pow,
    div_eq_mul_inv,ENNReal.mul_inv (Or.inr hrt) (Or.inr hr0),div_eq_mul_inv]
  calc
    _ =
        newtonianCoefficient d*((ENNReal.ofReal a)^(d-2))⁻¹*
          (((r : ENNReal)^(d-2))⁻¹*(r : ENNReal)^(d-2))*newtonianCapacityOn d K := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hr0 hrt,mul_one]

theorem newtonianSphereLevel_capacity_gap_pos (d : ℕ) (hd : 3≤d)
    (K : Set (Euclidean d)) (hK : IsCompact K) (hcap : newtonianCapacityOn d K≠0) :
    0<(newtonianSphereLevel d 1*newtonianCapacityOn d K).toReal-
      (newtonianSphereLevel d (3/2)*newtonianCapacityOn d K).toReal := by
  have hct := newtonianCapacityOn_ne_top d K hK (nonempty_of_newtonianCapacityOn_ne_zero d K hcap)
  have hp : 0<(newtonianCoefficient d).toReal*(newtonianCapacityOn d K).toReal :=
    mul_pos (ENNReal.toReal_pos (newtonianCoefficient_pos d).ne' (newtonianCoefficient_ne_top d hd))
      (ENNReal.toReal_pos hcap hct)
  have hden : 1<(3/2 : ℝ)^(d-2) := one_lt_pow₀ (by norm_num) (by omega)
  have hh := div_lt_self hp hden
  apply sub_pos.mpr
  simpa only [newtonianSphereLevel,ENNReal.toReal_mul,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ)≤1),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ)≤3/2),one_pow,div_one,div_mul_eq_mul_div] using hh

end HarmonicMeasure.Potential
