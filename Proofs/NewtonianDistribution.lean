module

public import NewtonianGreen

@[expose] public section


/-!
# Scalar Newtonian regularization and local integrability

This continues the actual Green-identity development. The positive scalar
profile uses the explicit volume-normalized coefficient and is the negative
of the genuine regularized primitive in the attributed Apache-2.0 Elliptic
port. The parameter limit and second-derivative test identity are proved
from these explicit functions, rather than supplied as fields of an object.
-/

noncomputable section

open MeasureTheory Filter Set PDE PDE.NewtonRepresentation
open scoped Topology

namespace HarmonicMeasure.Potential.Native

variable {d : ℕ}

def scalarCoefficient (d : ℕ) : ℝ := newtonConst d / ((d : ℝ) - 2)

/-- A real, Lebesgue-a.e. representative of the singular kernel. Its assigned
value at the pole is not used to replace the infinite diagonal value of the
extended-valued Newtonian energy kernel. -/
def scalarFundamental (d : ℕ) (z : Vec d) : ℝ :=
  scalarCoefficient d * vecEuclideanNorm z ^ (2 - (d : ℝ))

def scalarRegularization (d : ℕ) (ε : ℝ) (z : Vec d) : ℝ :=
  scalarCoefficient d * (vecNormSq z + ε ^ 2) ^ (1 - (d : ℝ) / 2)

theorem scalarCoefficient_pos (hd : 3 ≤ d) : 0 < scalarCoefficient d := by
  have hdr : (3 : ℝ) ≤ d := by exact_mod_cast hd
  exact div_pos (newtonConst_pos (by omega)) (by linarith)

theorem scalarFundamental_nonneg (hd : 3 ≤ d) (z : Vec d) :
    0 ≤ scalarFundamental d z :=
  mul_nonneg (scalarCoefficient_pos hd).le
    (Real.rpow_nonneg (vecEuclideanNorm_nonneg _) _)

theorem scalarRegularization_nonneg (hd : 3 ≤ d) (ε : ℝ) (z : Vec d) :
    0 ≤ scalarRegularization d ε z := by
  exact mul_nonneg (scalarCoefficient_pos hd).le
    (Real.rpow_nonneg (add_nonneg (vecNormSq_nonneg _) (sq_nonneg _)) _)

theorem scalarRegularization_eq_neg_regPotential (hd : 3 ≤ d)
    (ε : ℝ) (z : Vec d) :
    scalarRegularization d ε z = -regPotential d ε z := by
  have hdr : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hden : 1 - (d : ℝ) / 2 ≠ 0 := by linarith
  have hd2 : (d : ℝ) - 2 ≠ 0 := by linarith
  have h2d : 2 - (d : ℝ) ≠ 0 := by linarith
  have hc : newtonConst d / ((d : ℝ) - 2) =
      -(newtonConst d / 2 / (1 - (d : ℝ) / 2)) := by
    field_simp [hden, hd2, h2d]
    ring
  unfold scalarRegularization scalarCoefficient regPotential regG
  rw [ite_eq_right (by omega : d ≠ 2), hc]
  ring

theorem scalarRegularization_zero_eq (d : ℕ) (z : Vec d) :
    scalarRegularization d 0 z = scalarFundamental d z := by
  unfold scalarRegularization scalarFundamental
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  congr 1
  rw [← vecEuclideanNorm_sq, ← Real.rpow_natCast (vecEuclideanNorm z) 2,
    ← Real.rpow_mul (vecEuclideanNorm_nonneg z)]
  congr 1
  push_cast
  ring

theorem scalarRegularization_le (hd : 3 ≤ d) (ε : ℝ) {z : Vec d}
    (hz : z ≠ 0) : scalarRegularization d ε z ≤ scalarFundamental d z := by
  have hq : 0 < vecNormSq z := lt_of_le_of_ne (vecNormSq_nonneg z)
    (fun h => hz (vecNormSq_eq_zero h.symm))
  have hdr : (3 : ℝ) ≤ d := by exact_mod_cast hd
  rw [← scalarRegularization_zero_eq]
  unfold scalarRegularization
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hq (by nlinarith [sq_nonneg ε]) (by linarith))
    (scalarCoefficient_pos hd).le

theorem scalarFundamental_le_rieszKernelOne (hd : 3 ≤ d) {R : ℝ}
    {z : Vec d} (hz : z ≠ 0) (hR : vecEuclideanNorm z ≤ R) :
    scalarFundamental d z ≤ scalarCoefficient d * R * rieszKernelOne d z := by
  have hn : 0 < vecEuclideanNorm z := vecEuclideanNorm_pos_iff.mpr hz
  have heq : vecEuclideanNorm z ^ (2 - (d : ℝ)) =
      vecEuclideanNorm z * vecEuclideanNorm z ^ (1 - (d : ℝ)) := by
    calc
      vecEuclideanNorm z ^ (2 - (d : ℝ)) =
          vecEuclideanNorm z ^ (1 + (1 - (d : ℝ))) := by congr 1; ring
      _ = vecEuclideanNorm z ^ (1 : ℝ) * vecEuclideanNorm z ^ (1 - (d : ℝ)) :=
        Real.rpow_add hn _ _
      _ = _ := by rw [Real.rpow_one]
  unfold scalarFundamental rieszKernelOne
  rw [heq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hR (scalarCoefficient_pos hd).le)
    (Real.rpow_nonneg (vecEuclideanNorm_nonneg _) _)

theorem measurable_scalarFundamental (d : ℕ) : Measurable (scalarFundamental d) :=
  measurable_const.mul (measurable_vecEuclideanNorm.pow_const _)

theorem scalarFundamental_zero (hd : 3 ≤ d) : scalarFundamental d (0 : Vec d) = 0 := by
  have hdr : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have he : 2 - (d : ℝ) ≠ 0 := by linarith
  have hn : vecEuclideanNorm (0 : Vec d) = 0 := by
    simp [vecEuclideanNorm, vecNormSq, vecDot]
  simp only [scalarFundamental, hn, Real.zero_rpow he, mul_zero]

theorem integrableOn_scalarFundamental (hd : 3 ≤ d) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (scalarFundamental d) (euclideanBall (0 : Vec d) R) := by
  have hi := integrableOn_rieszKernelOne_of_subset_closedBall
    (by omega : 2 ≤ d) (0 : Vec d) hR
    (euclideanBall_subset_euclideanClosedBall (0 : Vec d) R)
  simp only [sub_zero] at hi
  refine (hi.const_mul (scalarCoefficient d * R)).mono'
    (measurable_scalarFundamental d).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_euclideanBall (0 : Vec d) R)] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (scalarFundamental_nonneg hd z)]
  by_cases hz0 : z = 0
  · rw [hz0, scalarFundamental_zero hd]
    exact mul_nonneg (mul_nonneg (scalarCoefficient_pos hd).le hR.le)
      (rieszKernelOne_nonneg _)
  · have hn := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hz
    rw [sub_zero] at hn
    exact scalarFundamental_le_rieszKernelOne hd hz0 hn.le

theorem integrable_scalarFundamental_mul (hd : 3 ≤ d) {h : Vec d → ℝ}
    (hh : Continuous h) (hc : HasCompactSupport h) :
    Integrable (fun y => scalarFundamental d y * h y) := by
  obtain ⟨R, hR, hKR⟩ := exists_subset_euclideanBall_of_isCompact hc
  let localProfile : Vec d → ℝ :=
    (euclideanBall (0 : Vec d) R).indicator (scalarFundamental d)
  have hi : Integrable localProfile :=
    (integrable_indicator_iff (measurableSet_euclideanBall _ _)).2
      (integrableOn_scalarFundamental hd hR)
  have hi' := hi.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hh hc
  refine hi'.congr (Eventually.of_forall (fun y => ?_))
  by_cases hy : y ∈ tsupport h
  · simp [localProfile, indicator_of_mem (hKR hy), smul_eq_mul, mul_comm]
  · simp [image_eq_zero_of_notMem_tsupport hy]

end HarmonicMeasure.Potential.Native

