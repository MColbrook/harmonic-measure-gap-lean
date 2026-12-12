module

public import HarmonicMeasure.ContactGeometry.ContactSecondVariation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Hermitian

@[expose] public section


/-! A genuinely constructed normal-adapted orthonormal frame and the actual
normalized tangent Hessian from the paper. -/
noncomputable section
open MeasureTheory Set Filter Matrix
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace BigOperators

namespace HarmonicMeasure.Contact

theorem exists_normal_adapted_frame (m : ℕ) (n : Ambient (m + 1)) (hn : ‖n‖ = 1) :
    ∃ b : OrthonormalBasis (Fin (m + 1)) ℝ (Ambient (m + 1)), b 0 = n := by
  classical
  let f : Fin (m + 1) → Ambient (m + 1) := fun _ => n
  have hOn : Orthonormal ℝ (({(0 : Fin (m + 1))} : Set (Fin (m + 1))).domRestrict f) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subtype.ext (by simpa using i.property.trans j.property.symm)
    simp [hij, f, real_inner_self_eq_norm_sq, hn]
  have hcard : Module.finrank ℝ (Ambient (m + 1)) = Fintype.card (Fin (m + 1)) := by simp [Ambient]
  obtain ⟨b, hb⟩ := hOn.exists_orthonormalBasis_extension_of_card_eq hcard
  exact ⟨b, hb 0 (by simp)⟩

def tangentHessianMatrix (m : ℕ) (v : Ambient (m + 1) → ℝ) (x : Ambient (m + 1))
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Ambient (m + 1))) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => inner ℝ (b i.succ) (rawHessian v x (b j.succ))

def normalizedTangentMatrix (m : ℕ) (v : Ambient (m + 1) → ℝ) (x : Ambient (m + 1))
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Ambient (m + 1))) : Matrix (Fin m) (Fin m) ℝ :=
  (energyWeight v x)⁻¹ • tangentHessianMatrix m v x b

def normalizedMixedVector (m : ℕ) (v : Ambient (m + 1) → ℝ) (x : Ambient (m + 1))
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Ambient (m + 1))) : Fin m → ℝ :=
  fun i => inner ℝ (b i.succ) (rawHessian v x (normalMap (m + 1) v x)) / energyWeight v x

def normalizedNormalCurvature (m : ℕ) (v : Ambient (m + 1) → ℝ) (x : Ambient (m + 1)) : ℝ :=
  normalSecond (rawHessian v x) (gradient v x) / energyWeight v x

def normalizedRadius (m : ℕ) (v : Ambient (m + 1) → ℝ) (r : ℝ) (x : Ambient (m + 1)) : ℝ :=
  r * energyWeight v x / ‖gradient v x‖

theorem normalizedTangentMatrix_isHermitian (m : ℕ) (v : Ambient (m + 1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (x : Ambient (m + 1))
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Ambient (m + 1))) :
    (normalizedTangentMatrix m v x b).IsHermitian := by
  change (normalizedTangentMatrix m v x b)ᴴ = normalizedTangentMatrix m v x b
  ext i j
  simp only [Matrix.conjTranspose_apply, normalizedTangentMatrix, Matrix.smul_apply,
    smul_eq_mul, tangentHessianMatrix, star_mul, star_inv, star_trivial]
  exact congrArg (fun t : ℝ => (energyWeight v x)⁻¹ * t)
    (rawHessian_symmetric (m + 1) v hv x (b j.succ) (b i.succ))

theorem normalizedTangentMatrix_trace (m : ℕ) (v : Ambient (m + 1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (x : Ambient (m + 1)) (hpos : 0 < v x) (hg : gradient v x ≠ 0)
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Ambient (m + 1)))
    (hb : b 0 = normalMap (m + 1) v x) :
    (normalizedTangentMatrix m v x b).trace = -curvature v x := by
  have hW : energyWeight v x ≠ 0 := (pointWeight_pos (v x) (gradient v x) hpos (norm_pos_iff.mpr hg)).ne'
  have htrace := LinearMap.trace_eq_sum_inner (rawHessian v x).toLinearMap b
  change hessianTrace v x = ∑ i : Fin (m + 1), inner ℝ (b i) (rawHessian v x (b i)) at htrace
  rw [Fin.sum_univ_succ, hb] at htrace
  have hsum : (normalizedTangentMatrix m v x b).trace =
      (energyWeight v x)⁻¹ * ∑ i : Fin m, inner ℝ (b i.succ) (rawHessian v x (b i.succ)) := by
    simp only [Matrix.trace, normalizedTangentMatrix, Matrix.diag_apply, Matrix.smul_apply,
      smul_eq_mul, tangentHessianMatrix]
    rw [Finset.mul_sum]
  rw [hsum, curvature, pointCurvature, if_pos (norm_pos_iff.mpr hg)]
  change _ = -((normalSecond (rawHessian v x) (gradient v x) - hessianTrace v x) / energyWeight v x)
  unfold normalSecond
  change _ = -((inner ℝ (normalMap (m + 1) v x) (rawHessian v x (normalMap (m + 1) v x)) -
    hessianTrace v x) / energyWeight v x)
  field_simp [hW]
  linarith

end HarmonicMeasure.Contact

