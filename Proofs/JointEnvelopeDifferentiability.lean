module

public import RadialEnvelopeDerivative
public import FullWeightDifferentiability
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section


/-! Actual joint differentiability of F almost everywhere, and measurable
actual radial derivative. This does not impose continuity across jumps of
the right derivative. Null weight exceptions are handled in contact coordinates. -/
noncomputable section
open Set Filter MeasureTheory
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace
namespace HarmonicMeasure.Contact

def jointRadialEnvelope (d : ℕ) (v : Ambient d → ℝ) (L : ℝ → ℝ) (p : ℝ × Ambient d) : ℝ :=
  radialEnvelopeFunctional d v L p.1 p.2

def jointRadialDerivative (d : ℕ) (v : Ambient d → ℝ) (L : ℝ → ℝ) (p : ℝ × Ambient d) : ℝ :=
  deriv (fun r => radialEnvelopeFunctional d v L r p.2) p.1

theorem rightDeriv_eq_joint_fderiv (d : ℕ) (v : Ambient d → ℝ) (p : ℝ × Ambient d)
    (hQ : DifferentiableAt ℝ (fun q : ℝ × Ambient d => ballMaximum d v q.1 q.2) p) :
    radiusRightDerivative d v p.2 p.1=
      (fderiv ℝ (fun q : ℝ × Ambient d => ballMaximum d v q.1 q.2) p) (1,0) := by
  have hPar : HasDerivAt (fun r : ℝ => (r,p.2)) (1,(0 : Ambient d)) p.1 := by
    exact (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hD := hQ.hasFDerivAt.comp_hasDerivAt p.1 hPar
  exact hD.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi p.1)

theorem actual_joint_rightDeriv_differentiableAt (d : ℕ) (v : Ambient d → ℝ)
    (p : ℝ × Ambient d)
    (hQ : ContDiffAt ℝ 2 (fun q : ℝ × Ambient d => ballMaximum d v q.1 q.2) p) :
    DifferentiableAt ℝ (fun q : ℝ × Ambient d => radiusRightDerivative d v q.2 q.1) p := by
  let Q : ℝ × Ambient d → ℝ := fun q => ballMaximum d v q.1 q.2
  have hQ1 : ContDiffAt ℝ 1 Q p := hQ.of_le (by norm_num)
  have hDF : ContDiffAt ℝ 1 (fderiv ℝ Q) p := hQ.fderiv_right (by norm_num)
  have hEval : DifferentiableAt ℝ (fun q : ℝ × Ambient d => (fderiv ℝ Q q) (1,(0 : Ambient d))) p :=
    (hDF.differentiableAt (by norm_num)).clm_apply (differentiableAt_const (1,(0 : Ambient d)))
  have hEq : (fun q : ℝ × Ambient d => radiusRightDerivative d v q.2 q.1)=ᶠ[𝓝 p]
      (fun q => (fderiv ℝ Q q) (1,(0 : Ambient d))) := by
    filter_upwards [hQ1.eventually (by norm_num)] with q hq
    exact rightDeriv_eq_joint_fderiv d v q (hq.differentiableAt (by norm_num))
  exact hEval.congr_of_eventuallyEq hEq

theorem actual_joint_radialEnvelope_differentiableAt (m : ℕ) (v : Ambient (m+1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (r : ℝ) (hr : 0<r) (x : Ambient (m+1)) (hpos : 0<v x)
    (hx : x∈interiorContactSet (m+1) v r) (htrace : ∀ z, 0<hessianTrace v z)
    (L : ℝ → ℝ) (hL : DifferentiableAt ℝ L (normalizedRadius m v r x)) :
    DifferentiableAt ℝ (jointRadialEnvelope (m+1) v L) (jointContactMap (m+1) v (r,x)) := by
  let p := jointContactMap (m+1) v (r,x)
  have hQ := actual_ballMaximum_contDiffAt_of_interior m v hv (r,x) hpos hr hx htrace
  have hRD := actual_joint_rightDeriv_differentiableAt (m+1) v p (hQ.of_le (by simp))
  have hQD := hQ.differentiableAt (by simp)
  obtain ⟨R,hrR,hR⟩ := hx.2
  have hC := contactRadii_downward_closed (m+1) v x hR hr hrR.le
  have hqValue : ballMaximum (m+1) v p.1 p.2=v x :=
    ballMaximum_eq_of_isMaxOn (m+1) v r p.2 x hC.2.1 hC.2.2
  have hRDValue : radiusRightDerivative (m+1) v p.2 p.1=‖gradient v x‖ :=
    (actual_ballMaximum_radius_hasDerivAt m v hv r hr x hpos hx htrace).hasDerivWithinAt.derivWithin
      (uniqueDiffWithinAt_Ioi r)
  have hQne : ballMaximum (m+1) v p.1 p.2≠0 := by rw [hqValue];exact hpos.ne'
  have hrne : p.1≠0 := hr.ne'
  have hZ : p.1*radiusRightDerivative (m+1) v p.2 p.1/ballMaximum (m+1) v p.1 p.2=
      normalizedRadius m v r x := by
    rw [hRDValue,hqValue]
    change r*‖gradient v x‖/v x=normalizedRadius m v r x
    unfold normalizedRadius energyWeight pointWeight
    field_simp [(norm_pos_iff.mpr hx.1).ne',hpos.ne']
  have hFst : DifferentiableAt ℝ (fun q : ℝ × Ambient (m+1) => q.1) p := differentiableAt_fst
  have hZD : DifferentiableAt ℝ
      (fun q : ℝ × Ambient (m+1) => q.1*radiusRightDerivative (m+1) v q.2 q.1/ballMaximum (m+1) v q.1 q.2) p :=
    by
      simp only [div_eq_mul_inv]
      convert! (hFst.mul hRD).mul (hQD.inv hQne) using 1
  have hLD : DifferentiableAt ℝ L
      (p.1*radiusRightDerivative (m+1) v p.2 p.1/ballMaximum (m+1) v p.1 p.2) := by rw [hZ];exact hL
  have hRatio : DifferentiableAt ℝ
      (fun q : ℝ × Ambient (m+1) => radiusRightDerivative (m+1) v q.2 q.1/q.1) p := by
    simp only [div_eq_mul_inv]
    convert! hRD.mul (hFst.inv hrne) using 1
  have hF := hRatio.mul (hLD.comp p hZD)
  convert! hF using 1

theorem actual_joint_radialEnvelope_ae_differentiable (m : ℕ) (v : Ambient (m+1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0<v x) (htrace : ∀ z, 0<hessianTrace v z)
    {G : ℝ → ℝ} (hG : Relaxation.IsWeight G) {ε : ℝ} (hε : 0<ε) :
    ∀ᵐ q : ℝ × Ambient (m+1) ∂((volume : Measure ℝ).prod (volume : Measure (Ambient (m+1)))),
      0<q.1 → DifferentiableAt ℝ (jointRadialEnvelope (m+1) v (fullCutoffWeight G ε)) q := by
  filter_upwards [actual_contact_weight_differentiable_ae m v hv hpos htrace hG hε] with q hq hqr
  obtain ⟨p,hp,hpq,hL⟩ := hq hqr
  rw [←hpq]
  exact actual_joint_radialEnvelope_differentiableAt m v hv p.1 hp.1 p.2 (hpos p.2) hp.2 htrace _ hL

theorem actual_joint_radialDerivative_aestronglyMeasurable (m : ℕ) (v : Ambient (m+1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0<v x) (htrace : ∀ z, 0<hessianTrace v z)
    {G : ℝ → ℝ} (hG : Relaxation.IsWeight G) {ε : ℝ} (hε : 0<ε) :
    AEStronglyMeasurable (jointRadialDerivative (m+1) v (fullCutoffWeight G ε))
      (((volume : Measure ℝ).prod (volume : Measure (Ambient (m+1)))).restrict {q | 0<q.1}) := by
  let F := jointRadialEnvelope (m+1) v (fullCutoffWeight G ε)
  have hEq : jointRadialDerivative (m+1) v (fullCutoffWeight G ε) =ᵐ[
      (((volume : Measure ℝ).prod (volume : Measure (Ambient (m+1)))).restrict {q | 0<q.1})]
      (fun q => (fderiv ℝ F q) (1,(0 : Ambient (m+1)))) := by
    rw [EventuallyEq,ae_restrict_iff' (measurableSet_lt measurable_const measurable_fst)]
    filter_upwards [actual_joint_radialEnvelope_ae_differentiable m v hv hpos htrace hG hε] with q hq hqr
    have hPar : HasDerivAt (fun r : ℝ => (r,q.2)) (1,(0 : Ambient (m+1))) q.1 := by
      exact (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
    exact ((hq hqr).hasFDerivAt.comp_hasDerivAt q.1 hPar).deriv
  have hMeas : Measurable (fun q => (fderiv ℝ F q) (1,(0 : Ambient (m+1)))) :=
    measurable_fderiv_apply_const ℝ F _
  exact hMeas.aestronglyMeasurable.congr hEq.symm

end HarmonicMeasure.Contact
