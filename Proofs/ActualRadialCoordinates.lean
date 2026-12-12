module

public import ActualSpatialEnvelopeBudget
public import MeasurableNormalFrame
public import ContinuedWeightTail
public import HarmonicMeasure.ContactGeometry.SignedContactArea

@[expose] public section


/-! An actual normal-adapted frame is constructed by a measurable
orthogonal reflection. Mathlib supplies reflection_sub; measurability is
proved from its explicit projection formula and is never assumed. -/
noncomputable section
open Set Filter MeasureTheory Matrix
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace BigOperators
namespace HarmonicMeasure.Contact

def selectedNormalFrame (m : ℕ) (v : Ambient (m+1) → ℝ) (x : Ambient (m+1)) :
    OrthonormalBasis (Fin (m+1)) ℝ (Ambient (m+1)) := reflectionNormalFrame m v x

theorem selectedNormalFrame_zero (m : ℕ) (v : Ambient (m+1) → ℝ) (x : Ambient (m+1))
    (hg : gradient v x≠0) : selectedNormalFrame m v x 0=normalMap (m+1) v x :=
  reflectionNormalFrame_zero m v x hg

theorem selectedNormalFrame_measurable (m : ℕ) (v : Ambient (m+1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (i : Fin (m+1)) : Measurable (fun x => selectedNormalFrame m v x i) :=
  reflectionNormalFrame_measurable m v hv i

def actualTangentMatrix (m : ℕ) (v : Ambient (m+1) → ℝ) (x : Ambient (m+1)) :
    Matrix (Fin m) (Fin m) ℝ := normalizedTangentMatrix m v x (selectedNormalFrame m v x)

def actualMixedVector (m : ℕ) (v : Ambient (m+1) → ℝ) (x : Ambient (m+1)) : Fin m → ℝ :=
  normalizedMixedVector m v x (selectedNormalFrame m v x)

def actualRadialJ (m : ℕ) (v : Ambient (m+1) → ℝ) (x : Ambient (m+1)) (z : ℝ) : ℝ :=
  Matrix.det (1-z • actualTangentMatrix m v x)

def actualRadialM (m : ℕ) (v : Ambient (m+1) → ℝ) (x : Ambient (m+1)) (z : ℝ) : ℝ :=
  mixedJacobian (actualTangentMatrix m v x) (actualMixedVector m v x) (normalizedNormalCurvature m v x) z

def actualRadialIntegrand (m : ℕ) (v : Ambient (m+1) → ℝ) (G : ℝ → ℝ) (ε : ℝ)
    (x : Ambient (m+1)) (z : ℝ) : ℝ :=
  radialIntegrand (actualRadialJ m v x z) (actualRadialM m v x z)
    (fullCutoffWeight G ε z) (deriv (fullCutoffWeight G ε) z) z

theorem actualTangentMatrix_isHermitian (m : ℕ) (v : Ambient (m+1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (x : Ambient (m+1)) : (actualTangentMatrix m v x).IsHermitian :=
  normalizedTangentMatrix_isHermitian m v hv x _

theorem actualTangentMatrix_trace (m : ℕ) (v : Ambient (m+1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (x : Ambient (m+1)) (hpos : 0<v x) (hg : gradient v x≠0) :
    (actualTangentMatrix m v x).trace = -curvature v x :=
  normalizedTangentMatrix_trace m v hv x hpos hg _ (selectedNormalFrame_zero m v x hg)

theorem actualRadialJ_eq_contactJacobian (m : ℕ) (v : Ambient (m+1) → ℝ)
    (x : Ambient (m+1)) (hpos : 0<v x) (hg : gradient v x≠0) (r : ℝ) :
    actualRadialJ m v x (normalizedRadius m v r x)=contactJacobian (m+1) v r x := by
  exact (contactJacobian_eq_normalized_tangent_det m v x hpos hg r _ (selectedNormalFrame_zero m v x hg)).symm

theorem actual_radialDerivative_contact_identity (m : ℕ) (v : Ambient (m+1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0<v x) (htrace : ∀ z, 0<hessianTrace v z)
    (G : ℝ → ℝ) (ε : ℝ) (r : ℝ) (hr : 0<r) (x : Ambient (m+1))
    (hx : x∈interiorContactSet (m+1) v r)
    (hL : DifferentiableAt ℝ (fullCutoffWeight G ε) (normalizedRadius m v r x)) :
    contactJacobian (m+1) v r x*
      jointRadialDerivative (m+1) v (fullCutoffWeight G ε) (jointContactMap (m+1) v (r,x))=
      energyWeight v x*(‖gradient v x‖/v x)*actualRadialIntegrand m v G ε x (normalizedRadius m v r x) := by
  have h := (actual_radialEnvelope_derivative m v hv r hr x (hpos x) hx htrace
    (selectedNormalFrame m v x) (selectedNormalFrame_zero m v x hx.1) (fullCutoffWeight G ε) hL).2
  have hg : ‖gradient v x‖≠0 := (norm_pos_iff.mpr hx.1).ne'
  have hW : energyWeight v x≠0 := (pointWeight_pos (v x) (gradient v x) (hpos x) (norm_pos_iff.mpr hx.1)).ne'
  change jointRadialDerivative (m+1) v (fullCutoffWeight G ε) (jointContactMap (m+1) v (r,x))*
    contactJacobian (m+1) v r x*(v x/‖gradient v x‖)/energyWeight v x=
      actualRadialIntegrand m v G ε x (normalizedRadius m v r x) at h
  calc
    _ = (jointRadialDerivative (m+1) v (fullCutoffWeight G ε) (jointContactMap (m+1) v (r,x))*
        contactJacobian (m+1) v r x*(v x/‖gradient v x‖)/energyWeight v x)*
          energyWeight v x*(‖gradient v x‖/v x) := by field_simp [hg,hW,(hpos x).ne'] <;>ring
    _ = _ := by rw [h];ring

theorem actual_contact_coordinates_weight_differentiable_ae (m : ℕ) (v : Ambient (m+1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0<v x)
    {G : ℝ → ℝ} (hG : Relaxation.IsWeight G) {ε : ℝ} (hε : 0<ε) :
    ∀ᵐ p : ℝ × Ambient (m+1) ∂((volume : Measure ℝ).prod (volume : Measure (Ambient (m+1)))),
      p∈jointInteriorContactSet (m+1) v →
        DifferentiableAt ℝ (fullCutoffWeight G ε) (normalizedRadius m v p.1 p.2) := by
  let N := {z : ℝ | 0<z ∧ ¬DifferentiableAt ℝ (fullCutoffWeight G ε) z}
  have hNm : MeasurableSet N := measurableSet_Ioi.inter
    (measurableSet_of_differentiableAt ℝ (fullCutoffWeight G ε)).compl
  have hN : (volume : Measure ℝ) N=0 := by
    simpa only [N,not_imp] using ae_iff.mp (fullCutoffWeight_ae_differentiable hG hε)
  have hAvoid : ∀ᵐ p : ℝ × Ambient (m+1) ∂((volume : Measure ℝ).prod (volume : Measure (Ambient (m+1)))),
      p∉normalizedRadiusBadSet m v N := by
    rw [ae_iff]
    simp only [not_not]
    convert! normalizedRadiusBadSet_null m v hv hpos N hNm hN using 1
  filter_upwards [hAvoid] with p hp hpi
  have hz := normalizedRadius_pos m v p.2 (hpos p.2) hpi.2.1 p.1 hpi.1
  by_contra hBad
  exact hp ⟨hpi.2.1,⟨hz,hBad⟩⟩

theorem actual_radialDerivative_contact_identity_ae (m : ℕ) (v : Ambient (m+1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0<v x) (htrace : ∀ z, 0<hessianTrace v z)
    {G : ℝ → ℝ} (hG : Relaxation.IsWeight G) {ε : ℝ} (hε : 0<ε) :
    ∀ᵐ p : ℝ × Ambient (m+1) ∂((volume : Measure ℝ).prod (volume : Measure (Ambient (m+1)))),
      p∈jointInteriorContactSet (m+1) v →
        contactJacobian (m+1) v p.1 p.2*
          jointRadialDerivative (m+1) v (fullCutoffWeight G ε) (jointContactMap (m+1) v p)=
          energyWeight v p.2*(‖gradient v p.2‖/v p.2)*
            actualRadialIntegrand m v G ε p.2 (normalizedRadius m v p.1 p.2) := by
  filter_upwards [actual_contact_coordinates_weight_differentiable_ae m v hv hpos hG hε] with p hp hpi
  exact actual_radialDerivative_contact_identity m v hv hpos htrace G ε p.1 hpi.1 p.2 hpi.2 (hp hpi)

end HarmonicMeasure.Contact
