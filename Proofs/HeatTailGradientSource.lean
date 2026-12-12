module

public import HeatTailGradientFormula
public import HeatPointGradientCoefficient

@[expose] public section


/-! Actual gradient of the heat-tail potential as an integral against its source.
Genuine compact-source Fubini, not an assumed derivative representation. -/
noncomputable section
open Filter MeasureTheory Set Real
open scoped Topology
namespace HarmonicMeasure.Heat
open HarmonicMeasure.Reduction

def regularizedGradientVector (d : ℕ) (τ : ℝ) (z : Ambient d) : Ambient d :=
  regularizedGradientScalar d τ ‖z‖ • z

theorem gradient_regularizedPotential_source_integral (d : ℕ) (hd : 3≤d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ] {τ : ℝ} (hτ : 0<τ)
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ=0) (x : Ambient d) :
    gradient (fun z => (regularizedPotential d μ τ z).toReal) x =
      ∫ y,regularizedGradientVector d τ (x-y) ∂μ := by
  let _ := isFinite_heatTailParameterMeasure d hd μ hτ
  let _ := isFinite_inverseHeatTimeTailMeasure d hd hτ
  let F : ℝ × Ambient d → Ambient d := fun p =>
    (-(p.1/2)*heatTailProfile d p.1 (x-p.2)) • (x-p.2)
  have hF : Continuous F := by unfold F heatTailProfile;fun_prop
  have hi := HarmonicMeasure.integrable_continuous_of_compact_carried
    (heatTailParameterMeasure d μ τ) (Icc (0 : ℝ) τ⁻¹ ×ˢ K)
    (isCompact_Icc.prod hK) (heatTailParameterMeasure_carried d hd μ hτ K hK hμ) hF
  rw [gradient_regularizedPotential_compactified d hd μ hτ K hK hμ x]
  change (∫ p,F p ∂(inverseHeatTimeTailMeasure d τ).prod μ)=_
  rw [integral_prod_symm F hi]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    change (∫ u, (-(u/2)*heatTailProfile d u (x-y)) • (x-y)
      ∂inverseHeatTimeTailMeasure d τ)=_
    rw [integral_smul_const]
    unfold heatTailProfile
    rw [inverseHeatTime_gradientScalar d hτ ‖x-y‖]
    rfl

end HarmonicMeasure.Heat
