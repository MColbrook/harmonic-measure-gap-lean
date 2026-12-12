module

public import ActualMaximizingBranch
public import CofactorGeometry

@[expose] public section


/-! Genuine radial derivatives of the smooth maximizing branch. The branch
and its contact equation are constructed, then differentiated. The actual
mixed identity J d_r g = W M is therefore a conclusion.
-/
noncomputable section
open Set Filter MeasureTheory
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace

namespace HarmonicMeasure.Contact

theorem actual_ballMaximum_radius_contDiffAt (m : ℕ) (v : Ambient (m + 1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (r : ℝ) (hr : 0 < r) (x : Ambient (m + 1)) (hpos : 0 < v x)
    (hx : x ∈ interiorContactSet (m + 1) v r) (htrace : ∀ z, 0 < hessianTrace v z) :
    ContDiffAt ℝ ∞ (fun s : ℝ => ballMaximum (m + 1) v s (contactMap (m + 1) v r x)) r := by
  have hQ := actual_ballMaximum_contDiffAt_of_interior m v hv (r, x) hpos hr hx htrace
  have hPar : ContDiffAt ℝ ∞ (fun s : ℝ => (s, contactMap (m + 1) v r x)) r := by fun_prop
  have hComp : ContDiffAt ℝ ∞ ((fun q : ℝ × Ambient (m + 1) => ballMaximum (m + 1) v q.1 q.2) ∘
      (fun s : ℝ => (s, contactMap (m + 1) v r x))) r := hQ.comp r hPar
  convert! hComp using 1

theorem actual_ballMaximum_radius_hasDerivAt (m : ℕ) (v : Ambient (m + 1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (r : ℝ) (hr : 0 < r) (x : Ambient (m + 1)) (hpos : 0 < v x)
    (hx : x ∈ interiorContactSet (m + 1) v r) (htrace : ∀ z, 0 < hessianTrace v z) :
    HasDerivAt (fun s : ℝ => ballMaximum (m + 1) v s (contactMap (m + 1) v r x)) ‖gradient v x‖ r := by
  have hDiff := (actual_ballMaximum_radius_contDiffAt m v hv r hr x hpos hx htrace).differentiableAt (by simp)
  obtain ⟨R, hrR, hR⟩ := hx.2
  have hC := contactRadii_downward_closed (m + 1) v x hR hr hrR.le
  have hxQ := (ballMaximum_eq_of_isMaxOn (m + 1) v r _ x hC.2.1 hC.2.2).symm
  have hValue := ballMaximum_active_radius_deriv (m + 1) (by omega) v hv r hr
    (contactMap (m + 1) v r x) x hC.2.1 hxQ (fun z _ => htrace z) hDiff
  convert! hDiff.hasDerivAt using 1
  exact hValue.symm

theorem exists_actual_branch_mixed_derivative (m : ℕ) (v : Ambient (m + 1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (r : ℝ) (hr : 0 < r) (x : Ambient (m + 1)) (hpos : 0 < v x)
    (hx : x ∈ interiorContactSet (m + 1) v r) (htrace : ∀ z, 0 < hessianTrace v z)
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Ambient (m + 1)))
    (hb : b 0 = normalMap (m + 1) v x) :
    ∃ (χ : ℝ → Ambient (m + 1)) (a : Ambient (m + 1)),
      χ r = x ∧ ContDiffAt ℝ ∞ χ r ∧ HasDerivAt χ a r ∧
      (∀ᶠ s in 𝓝 r, 0 < s ∧ χ s ∈ Metric.closedBall (contactMap (m + 1) v r x) s ∧
        v (χ s) = ballMaximum (m + 1) v s (contactMap (m + 1) v r x)) ∧
      (ContinuousLinearMap.id ℝ (Ambient (m + 1)) - r • normalDerivative (m + 1) v x) a =
        normalMap (m + 1) v x ∧
      HasDerivAt (fun s : ℝ => ‖gradient v (χ s)‖)
        (inner ℝ (normalMap (m + 1) v x) (rawHessian v x a)) r ∧
      contactJacobian (m + 1) v r x * deriv (fun s : ℝ => ‖gradient v (χ s)‖) r =
        energyWeight v x * mixedJacobian (normalizedTangentMatrix m v x b)
          (normalizedMixedVector m v x b) (normalizedNormalCurvature m v x) (normalizedRadius m v r x) := by
  obtain ⟨e, ι, he, hι, hSmooth, hD, hRight, hMax⟩ :=
    exists_actual_smooth_maximizing_inverse m v hv (r, x) hpos hr hx htrace
  let y := contactMap (m + 1) v r x
  let χ : ℝ → Ambient (m + 1) := fun s => (ι (s, y)).2
  let a := (e.symm (1, (0 : Ambient (m + 1)))).2
  have hχr : χ r = x := congrArg Prod.snd hι
  have hPar : ContDiffAt ℝ ∞ (fun s : ℝ => (s, y)) r := by fun_prop
  have hχC : ContDiffAt ℝ ∞ χ r := contDiffAt_snd.comp r (hSmooth.comp r hPar)
  have hParD : HasDerivAt (fun s : ℝ => (s, y)) (1, (0 : Ambient (m + 1))) r := by
    exact (hasDerivAt_id r).prodMk (hasDerivAt_const r y)
  have hχD : HasDerivAt χ a r := by
    have hc := hD.snd.comp_hasDerivAt r hParD
    convert! hc using 1
  have hMaxR := hParD.continuousAt.tendsto.eventually hMax
  have hTrue : ∀ᶠ s in 𝓝 r, 0 < s ∧ χ s ∈ Metric.closedBall y s ∧
      v (χ s) = ballMaximum (m + 1) v s y := by
    filter_upwards [hMaxR] with s hs
    exact ⟨hs.1, hs.2.2.1, hs.2.2.2.1⟩
  have hLin : (fderiv ℝ (jointContactMap (m + 1) v) (r, x)) (e.symm (1, (0 : Ambient (m + 1)))) =
      (1, (0 : Ambient (m + 1))) := by
    rw [← he]
    exact e.apply_symm_apply _
  rw [(jointContactMap_hasFDerivAt (m + 1) v hv (r, x) hx.1).fderiv, blockContactDerivative_apply] at hLin
  have hTime₀ := congrArg Prod.fst hLin
  have hTime : (e.symm (1, (0 : Ambient (m + 1)))).1 = 1 := hTime₀
  have hSpace₀ := congrArg Prod.snd hLin
  have hSpace : (ContinuousLinearMap.id ℝ (Ambient (m + 1)) - r • normalDerivative (m + 1) v x) a +
      (e.symm (1, (0 : Ambient (m + 1)))).1 • (-normalMap (m + 1) v x) = 0 := hSpace₀
  rw [hTime, one_smul] at hSpace
  have hEq : (ContinuousLinearMap.id ℝ (Ambient (m + 1)) - r • normalDerivative (m + 1) v x) a =
      normalMap (m + 1) v x := sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hSpace)
  have hNorm : HasFDerivAt (fun z => ‖gradient v z‖)
      (fderiv ℝ (fun z => ‖gradient v z‖) x) (χ r) := by
    rw [hχr]
    exact (gradient_norm_differentiableAt (m + 1) v hv x hx.1).hasFDerivAt
  have hG : HasDerivAt (fun s : ℝ => ‖gradient v (χ s)‖)
      (inner ℝ (normalMap (m + 1) v x) (rawHessian v x a)) r := by
    have hc := hNorm.comp_hasDerivAt r hχD
    rw [gradient_norm_fderiv_apply (m + 1) v hv x hx.1 a] at hc
    convert! hc using 1
  refine ⟨χ, a, hχr, hχC, hχD, hTrue, hEq, hG, ?_⟩
  rw [hG.deriv]
  have hM := actual_mixedJacobian_of_contactDerivative_equation m v hv x a hpos hx.1 r b hb hEq
  have hW : energyWeight v x ≠ 0 := (pointWeight_pos (v x) (gradient v x) hpos (norm_pos_iff.mpr hx.1)).ne'
  field_simp [hW] at hM
  nlinarith

theorem actual_ballMaximum_joint_ae_contDiffAt (m : ℕ) (v : Ambient (m + 1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0 < v x) (htrace : ∀ z, 0 < hessianTrace v z) :
    ∀ᵐ q : ℝ × Ambient (m + 1) ∂((volume : Measure ℝ).prod (volume : Measure (Ambient (m + 1)))),
      0 < q.1 → ContDiffAt ℝ ∞ (fun p : ℝ × Ambient (m + 1) => ballMaximum (m + 1) v p.1 p.2) q := by
  filter_upwards [jointContactMap_image_ae (m + 1) (by omega) v hv htrace] with q hq hqr
  obtain ⟨p, hp, rfl⟩ := hq.mpr hqr
  exact actual_ballMaximum_contDiffAt_of_interior m v hv p (hpos p.2) hp.1 hp.2 htrace

end HarmonicMeasure.Contact

