module

public import ActualRightDerivativeBranch
public import HarmonicMeasure.MatrixScalarComparison

@[expose] public section


/-! Literal radial envelope functional and its ordinary derivative on the
actual smooth branch. The transformed expression is the paper's j(z). -/
noncomputable section
open Set Filter MeasureTheory
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace
namespace HarmonicMeasure.Contact

/-- The literal F(r,y), using Q's genuine right derivative at every radius. -/
def radialEnvelopeFunctional (d : ℕ) (v : Ambient d → ℝ) (L : ℝ → ℝ)
    (r : ℝ) (y : Ambient d) : ℝ :=
  (radiusRightDerivative d v y r/r)*
    L (r*radiusRightDerivative d v y r/ballMaximum d v r y)

theorem radialEnvelopeFunctional_gamma (d : ℕ) (v : Ambient d → ℝ) (L : ℝ → ℝ)
    (r : ℝ) (y : Ambient d) (hr : r ≠ 0) (hQ : ballMaximum d v r y ≠ 0) :
    radialEnvelopeFunctional d v L r y = (ballMaximum d v r y/r^2)*
      ((r*radiusRightDerivative d v y r/ballMaximum d v r y)*
        L (r*radiusRightDerivative d v y r/ballMaximum d v r y)) := by
  unfold radialEnvelopeFunctional
  field_simp [hr,hQ]

/-- Calculus of the literal scalar expression, with the two derivative
hypotheses later discharged by the actual maximizing-branch theorems. -/
theorem envelopeFunctional_hasDerivAt (q g L : ℝ → ℝ) (r g' D : ℝ)
    (hr : r ≠ 0) (hq : q r ≠ 0) (hqD : HasDerivAt q (g r) r)
    (hgD : HasDerivAt g g' r) (hLD : HasDerivAt L D (r*g r/q r)) :
    HasDerivAt (fun s : ℝ => (g s/s)*L (s*g s/q s))
      ((g'/r-g r/r^2)*L (r*g r/q r)+
        (g r/r)*D*(g r/q r+r*g'/q r-r*(g r)^2/(q r)^2)) r := by
  have hP := hgD.div (hasDerivAt_id r) hr
  have hZ := ((hasDerivAt_id r).mul hgD).div hqD hq
  have hL := hLD.comp r hZ
  have h := hP.mul hL
  convert! h using 1
  simp only [Pi.div_apply,Pi.mul_apply,Function.comp_apply,id_eq]
  field_simp [hr,hq]
  <;> ring

/-- The exact change-of-variable algebra behind the displayed radial j.
Here W=g²/q and J g'=W M are mathematical equalities, not assumptions
on the final geometry: the actual branch theorem proves both. -/
theorem envelope_derivative_radialIntegrand (r q g g' J M L D : ℝ)
    (hr : r ≠ 0) (hq : q ≠ 0) (hg : g ≠ 0) (hJ : J ≠ 0)
    (hMixed : J*g'=(g^2/q)*M) :
    (((g'/r-g/r^2)*L+(g/r)*D*(g/q+r*g'/q-r*g^2/q^2))*J*(q/g)/(g^2/q)) =
      radialIntegrand J M L D (r*g/q) := by
  have hg' : g'=(g^2/q)*M/J := (eq_div_iff hJ).mpr (by nlinarith [hMixed])
  rw [hg']
  unfold radialIntegrand
  field_simp [hr,hq,hg,hJ]
  <;> ring

/-- On every actual interior contact, differentiating the literal F and
changing the radial variable yields the actual matrix radial integrand. -/
theorem actual_radialEnvelope_derivative (m : ℕ) (v : Ambient (m+1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (r : ℝ) (hr : 0<r) (x : Ambient (m+1)) (hpos : 0<v x)
    (hx : x ∈ interiorContactSet (m+1) v r) (htrace : ∀ z, 0<hessianTrace v z)
    (b : OrthonormalBasis (Fin (m+1)) ℝ (Ambient (m+1)))
    (hb : b 0 = normalMap (m+1) v x) (L : ℝ → ℝ)
    (hL : DifferentiableAt ℝ L (normalizedRadius m v r x)) :
    DifferentiableAt ℝ (fun s => radialEnvelopeFunctional (m+1) v L s (contactMap (m+1) v r x)) r ∧
      deriv (fun s => radialEnvelopeFunctional (m+1) v L s (contactMap (m+1) v r x)) r *
        contactJacobian (m+1) v r x * (v x/‖gradient v x‖)/energyWeight v x =
        radialIntegrand (Matrix.det (1-normalizedRadius m v r x • normalizedTangentMatrix m v x b))
          (mixedJacobian (normalizedTangentMatrix m v x b) (normalizedMixedVector m v x b)
            (normalizedNormalCurvature m v x) (normalizedRadius m v r x))
          (L (normalizedRadius m v r x)) (deriv L (normalizedRadius m v r x))
            (normalizedRadius m v r x) := by
  let y := contactMap (m+1) v r x
  let q : ℝ → ℝ := fun s => ballMaximum (m+1) v s y
  let g : ℝ → ℝ := radiusRightDerivative (m+1) v y
  obtain ⟨a,hgD,hMixed⟩ := exists_actual_rightDeriv_mixed_derivative m v hv r hr x hpos hx htrace b hb
  have hqD := actual_ballMaximum_radius_hasDerivAt m v hv r hr x hpos hx htrace
  obtain ⟨R,hrR,hR⟩ := hx.2
  have hC := contactRadii_downward_closed (m+1) v x hR hr hrR.le
  have hq : q r=v x := ballMaximum_eq_of_isMaxOn (m+1) v r y x hC.2.1 hC.2.2
  have hg : g r=‖gradient v x‖ := hqD.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi r)
  have hZ : r*g r/q r=normalizedRadius m v r x := by
    rw [hg,hq]
    unfold normalizedRadius energyWeight pointWeight
    field_simp [(norm_pos_iff.mpr hx.1).ne',hpos.ne']
  have hqD' : HasDerivAt q (g r) r := by rw [hg]; exact hqD
  have hFD := envelopeFunctional_hasDerivAt q g L r (deriv g r) (deriv L (normalizedRadius m v r x))
    hr.ne' (hq.trans_ne hpos.ne') hqD' hgD.differentiableAt.hasDerivAt (by rw [hZ]; exact hL.hasDerivAt)
  have hJ := actual_interior_contactJacobian_pos m v hv x hpos r hr hx htrace
  have hMixed' : contactJacobian (m+1) v r x*deriv g r = ((g r)^2/q r)*
      mixedJacobian (normalizedTangentMatrix m v x b) (normalizedMixedVector m v x b)
        (normalizedNormalCurvature m v x) (normalizedRadius m v r x) := by
    rw [hg,hq]
    exact hMixed
  have hAlgebra := envelope_derivative_radialIntegrand r (q r) (g r) (deriv g r)
    (contactJacobian (m+1) v r x) _ (L (r*g r/q r)) (deriv L (normalizedRadius m v r x))
    hr.ne' (hq.trans_ne hpos.ne') (by rw [hg]; exact (norm_pos_iff.mpr hx.1).ne') hJ.ne' hMixed'
  have hDeriv : HasDerivAt (fun s => radialEnvelopeFunctional (m+1) v L s y)
      ((deriv g r/r-g r/r^2)*L (r*g r/q r)+(g r/r)*deriv L (normalizedRadius m v r x)*
        (g r/q r+r*deriv g r/q r-r*(g r)^2/(q r)^2)) r := by
    exact hFD
  refine ⟨hDeriv.differentiableAt,?_⟩
  rw [hDeriv.deriv,hZ,hg,hq]
  rw [hZ,hg,hq] at hAlgebra
  rw [contactJacobian_eq_normalized_tangent_det m v x hpos hx.1 r b hb] at hAlgebra ⊢
  exact hAlgebra

end HarmonicMeasure.Contact
