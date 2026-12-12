module

public import HeatTailSmooth

@[expose] public section


/-!
The gradient of the heat-tail potential. Integration over a compact carrier uses `HarmonicMeasure.CompactSmoothIntegral`, based on Patrick Massot's parametric integration results in Mathlib.
-/
noncomputable section
open Filter MeasureTheory Set Real InnerProductSpace
open scoped Topology ContDiff
namespace HarmonicMeasure.Heat
open HarmonicMeasure.Reduction

universe u
variable {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]

theorem gradient_integral_compact_carried (d : ℕ) (μ : Measure Y) [IsFiniteMeasure μ]
    (K : Set Y) (hK : IsCompact K) (hμ : μ Kᶜ=0)
    {F : Ambient d × Y → ℝ} (hF : ContDiff ℝ 1 F) (x : Ambient d) :
    gradient (fun z => ∫ y,F (z,y) ∂μ) x =
      ∫ y,gradient (fun z => F (z,y)) x ∂μ := by
  have hd := HarmonicMeasure.hasFDerivAt_integral_of_compact_carried μ K hK hμ hF x
  have he (y : Y) : fderiv ℝ (fun z : Ambient d => F (z,y)) x=
      HarmonicMeasure.firstPartial F (x,y) := by
    have hin : HasFDerivAt (fun z : Ambient d => (z,y))
        (ContinuousLinearMap.inl ℝ (Ambient d) Y) x := by
      convert (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x) using 1 <;>
        ext z <;> rfl
    exact ((hF.differentiable_one (x,y)).hasFDerivAt.comp x hin).fderiv
  unfold gradient
  rw [hd.fderiv]
  change (toDual ℝ (Ambient d)).symm.toContinuousLinearEquiv
    (∫ y,HarmonicMeasure.firstPartial F (x,y) ∂μ)=_
  rw [←(toDual ℝ (Ambient d)).symm.toContinuousLinearEquiv.integral_comp_comm]
  exact integral_congr_ae (ae_of_all _ fun y => by dsimp only;rw [he];rfl)

theorem heatTailProfile_hasFDerivAt (d : ℕ) (u : ℝ) (x : Ambient d) :
    HasFDerivAt (heatTailProfile d u)
      ((-(u/2)*heatTailProfile d u x) • innerSL ℝ x) x := by
  have hq : HasFDerivAt (fun y : Ambient d => ‖y‖^2) (2 • innerSL ℝ x) x := by
    simpa using (hasFDerivAt_id x).norm_sq
  have hh := ((hq.const_mul (-(u/4))).exp).const_mul ((4*Real.pi)^(-(d : ℝ)/2))
  have he : heatTailProfile d u=(fun y : Ambient d =>
      (4*Real.pi)^(-(d : ℝ)/2)*Real.exp (-(u/4)*‖y‖^2)) := by
    funext y
    unfold heatTailProfile
    congr 2
    ring
  rw [he]
  convert hh using 1
  ext z
  simp only [smul_apply,innerSL_apply_apply,smul_eq_mul]
  ring

theorem heatTailProfile_gradient_translate (d : ℕ) (u : ℝ) (x y : Ambient d) :
    gradient (fun z => heatTailProfile d u (z-y)) x =
      (-(u/2)*heatTailProfile d u (x-y)) • (x-y) := by
  have hd := (heatTailProfile_hasFDerivAt d u (x-y)).comp x
    ((hasFDerivAt_id x).sub_const y)
  have hd' : HasFDerivAt (fun z => heatTailProfile d u (z-y))
      ((-(u/2)*heatTailProfile d u (x-y)) • innerSL ℝ (x-y)) x := by
    simpa [Function.comp_def] using hd
  unfold gradient
  rw [hd'.fderiv]
  change (toDual ℝ (Ambient d)).symm
    ((-(u/2)*heatTailProfile d u (x-y)) • toDual ℝ (Ambient d) (x-y))=_
  rw [map_smul,LinearIsometryEquiv.symm_apply_apply]

theorem gradient_regularizedPotential_compactified (d : ℕ) (hd : 3≤d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ] {τ : ℝ} (hτ : 0<τ)
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ=0) (x : Ambient d) :
    gradient (fun z => (regularizedPotential d μ τ z).toReal) x =
      ∫ p : ℝ × Ambient d,
        (-(p.1/2)*heatTailProfile d p.1 (x-p.2)) • (x-p.2)
        ∂heatTailParameterMeasure d μ τ := by
  let _ := isFinite_heatTailParameterMeasure d hd μ hτ
  have he : (fun z => (regularizedPotential d μ τ z).toReal)=
      compactifiedHeatTail d μ τ :=
    funext (regularizedPotential_toReal_eq_compactifiedHeatTail d hd μ hτ K hK hμ)
  rw [he]
  unfold compactifiedHeatTail
  rw [gradient_integral_compact_carried d (heatTailParameterMeasure d μ τ)
    (Icc (0 : ℝ) τ⁻¹ ×ˢ K) (isCompact_Icc.prod hK)
    (heatTailParameterMeasure_carried d hd μ hτ K hK hμ)
    ((heatTailProfile_contDiff d).of_le (by simp)) x]
  exact integral_congr_ae (ae_of_all _ fun p =>
    heatTailProfile_gradient_translate d p.1 x p.2)

end HarmonicMeasure.Heat
