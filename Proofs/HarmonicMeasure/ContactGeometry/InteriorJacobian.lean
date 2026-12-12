module

public import HarmonicMeasure.ContactGeometry.NormalizedEndpoint
public import HarmonicMeasure.ContactGeometry.JointDeterminant
public import HarmonicMeasure.MatrixEndpoint

@[expose] public section


/-! Strict actual contact Jacobian before the genuine contact endpoint.
Reuses the existing attributed Hermitian endpoint theorem, with its endpoint
positivity now derived from the genuine geometric second variation.
-/
noncomputable section
open MeasureTheory Set Filter Matrix
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace BigOperators

namespace HarmonicMeasure.Contact

theorem normalizedRadius_pos (m : ℕ) (v : Ambient (m + 1) → ℝ)
    (x : Ambient (m + 1)) (hpos : 0 < v x) (hg : gradient v x ≠ 0)
    (r : ℝ) (hr : 0 < r) : 0 < normalizedRadius m v r x := by
  have hW : 0 < energyWeight v x := pointWeight_pos (v x) (gradient v x) hpos (norm_pos_iff.mpr hg)
  exact div_pos (mul_pos hr hW) (norm_pos_iff.mpr hg)

theorem normalizedRadius_strictMono (m : ℕ) (v : Ambient (m + 1) → ℝ)
    (x : Ambient (m + 1)) (hpos : 0 < v x) (hg : gradient v x ≠ 0) :
    StrictMono (fun r : ℝ => normalizedRadius m v r x) := by
  have hW : 0 < energyWeight v x := pointWeight_pos (v x) (gradient v x) hpos (norm_pos_iff.mpr hg)
  intro r R hrR
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hrR hW) (norm_pos_iff.mpr hg)

theorem actual_interior_normalized_posDef (m : ℕ) (v : Ambient (m + 1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (x : Ambient (m + 1)) (hpos : 0 < v x)
    (r : ℝ) (hr : 0 < r) (hx : x ∈ interiorContactSet (m + 1) v r)
    (htrace : ∀ z, 0 < hessianTrace v z)
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Ambient (m + 1)))
    (hb : b 0 = normalMap (m + 1) v x) :
    (1 - normalizedRadius m v r x • normalizedTangentMatrix m v x b).PosDef := by
  obtain ⟨R, hrR, hR⟩ := hx.2
  have hRpos : 0 < R := hr.trans hrR
  have hT := normalizedTangentMatrix_isHermitian m v hv x b
  have hEnd := actual_normalized_endpoint_posSemidef m v hv x hpos hx.1 R hR htrace b hb
  exact shifted_posDef_before_endpoint hT (normalizedRadius m v R x)
    (normalizedRadius_pos m v x hpos hx.1 R hRpos) hEnd (normalizedRadius m v r x)
    ⟨(normalizedRadius_pos m v x hpos hx.1 r hr).le,
      normalizedRadius_strictMono m v x hpos hx.1 hrR⟩

theorem actual_contactJacobian_nonneg (m : ℕ) (v : Ambient (m + 1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (x : Ambient (m + 1)) (hpos : 0 < v x) (hg : gradient v x ≠ 0)
    (r : ℝ) (hC : r ∈ contactRadii (m + 1) v x) (htrace : ∀ z, 0 < hessianTrace v z) :
    0 ≤ contactJacobian (m + 1) v r x := by
  obtain ⟨b, hb⟩ := exists_normal_adapted_frame m (normalMap (m + 1) v x)
    (unitGradient_norm_eq_one (m + 1) _ hg)
  rw [contactJacobian_eq_normalized_tangent_det m v x hpos hg r b hb]
  exact (actual_normalized_endpoint_posSemidef m v hv x hpos hg r hC htrace b hb).det_nonneg

theorem actual_interior_contactJacobian_pos (m : ℕ) (v : Ambient (m + 1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (x : Ambient (m + 1)) (hpos : 0 < v x)
    (r : ℝ) (hr : 0 < r) (hx : x ∈ interiorContactSet (m + 1) v r)
    (htrace : ∀ z, 0 < hessianTrace v z) : 0 < contactJacobian (m + 1) v r x := by
  obtain ⟨b, hb⟩ := exists_normal_adapted_frame m (normalMap (m + 1) v x)
    (unitGradient_norm_eq_one (m + 1) _ hx.1)
  rw [contactJacobian_eq_normalized_tangent_det m v x hpos hx.1 r b hb]
  exact (actual_interior_normalized_posDef m v hv x hpos r hr hx htrace b hb).det_pos

theorem normalMap_contDiffAt (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (x : Ambient d) (hg : gradient v x ≠ 0) :
    ContDiffAt ℝ ∞ (normalMap d v) x := by
  have hG := (smooth_gradient d v hv).contDiffAt (x := x)
  have hN := hG.norm ℝ hg
  exact (hN.inv (norm_pos_iff.mpr hg).ne').smul hG

theorem contactMap_contDiffAt (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (r : ℝ) (x : Ambient d) (hg : gradient v x ≠ 0) :
    ContDiffAt ℝ ∞ (contactMap d v r) x := by
  have hn := normalMap_contDiffAt d v hv x hg
  have hc : ContDiffAt ℝ ∞ (fun _ : Ambient d => r) x := contDiffAt_const
  convert! contDiffAt_id.sub (hc.smul hn) using 1

theorem jointContactMap_contDiffAt (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (p : ℝ × Ambient d) (hg : gradient v p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (jointContactMap d v) p := by
  have hn : ContDiffAt ℝ ∞ (fun q : ℝ × Ambient d => normalMap d v q.2) p := by
    have hc := (normalMap_contDiffAt d v hv p.2 hg).comp p contDiffAt_snd
    convert! hc using 1
  exact contDiffAt_fst.prodMk (contDiffAt_snd.sub (contDiffAt_fst.smul hn))

end HarmonicMeasure.Contact

