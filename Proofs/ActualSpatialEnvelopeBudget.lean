module

public import UniformEnvelopeZero
public import SpatialEnvelopeIntegration

@[expose] public section


/-! The actual spatial radius budget, including signed Bochner
integrability and Fubini, derived from actual Q and an actual compact
spatial cutoff. No desired geometric budget is an assumption. -/
noncomputable section
open Set Filter MeasureTheory
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace
namespace HarmonicMeasure.Contact

theorem actual_spatial_radialEnvelope_budget_on_ball (m : ℕ) (v ψ : Ambient (m+1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0<v x) (htrace : ∀ z, 0<hessianTrace v z)
    (P : ℝ) (hbound : ∀ z, v z≤P) (hψ : Continuous ψ) (hψI : Integrable ψ volume)
    (hψ0 : ∀ y, 0≤ψ y) (y₀ : Ambient (m+1)) (S : ℝ) (hS : 0≤S)
    (hSupp : ∀ y, ψ y≠0 → y∈Metric.closedBall y₀ S)
    {G : ℝ → ℝ} (hG : Relaxation.IsWeight G) {ε : ℝ} (hε : 0<ε) :
    Integrable (fun p : ℝ × Ambient (m+1) => ψ p.2*jointRadialDerivative (m+1) v (fullCutoffWeight G ε) p)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) ∧
      (∫ p : ℝ × Ambient (m+1), ψ p.2*jointRadialDerivative (m+1) v (fullCutoffWeight G ε) p
        ∂((volume.restrict (Ioc (0 : ℝ) 1)).prod volume))≤(P*(2*G 2))*(∫ y, ψ y) := by
  have hD := actual_joint_radialDerivative_aestronglyMeasurable m v hv hpos htrace hG hε
  have hDom : ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume : Measure (Ambient (m+1))))≤
      (((volume : Measure ℝ).prod (volume : Measure (Ambient (m+1)))).restrict {p | 0<p.1}) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact Measure.restrict_mono (by intro p hp;exact hp.1.1) le_rfl
  have hD1 := hD.mono_measure hDom
  obtain ⟨C,hC,hLower⟩ := exists_actual_compact_radialDerivative_lower_bound m v hv hpos P hbound
    y₀ S hS hG hε
  have hSec (y : Ambient (m+1)) : Integrable
      (fun r => jointRadialDerivative (m+1) v (fullCutoffWeight G ε) (r,y))
      (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (actual_radialEnvelope_full_radius_budget (m+1) v hv y (hpos y) P hbound hG hε).1.1
  have hUpper (y : Ambient (m+1)) :
      (∫ r, jointRadialDerivative (m+1) v (fullCutoffWeight G ε) (r,y)
        ∂(volume.restrict (Ioc (0 : ℝ) 1)))≤P*(2*G 2) := by
    have h := (actual_radialEnvelope_full_radius_budget (m+1) v hv y (hpos y) P hbound hG hε).2
    simpa only [jointRadialDerivative,intervalIntegral.integral_of_le zero_le_one] using h
  exact spatial_integrable_and_budget_of_sections _ ψ hψ hψI hψ0 hD1 hSec C (P*(2*G 2)) hC
    (fun y hy r hr => hLower y (hSupp y hy) r hr) hUpper

theorem actual_spatial_radialEnvelope_budget (m : ℕ) (v ψ : Ambient (m+1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0<v x) (htrace : ∀ z, 0<hessianTrace v z)
    (P : ℝ) (hbound : ∀ z, v z≤P) (hψ : Continuous ψ) (hψCompact : HasCompactSupport ψ)
    (hψ0 : ∀ y, 0≤ψ y)
    {G : ℝ → ℝ} (hG : Relaxation.IsWeight G) {ε : ℝ} (hε : 0<ε) :
    Integrable (fun p : ℝ × Ambient (m+1) => ψ p.2*jointRadialDerivative (m+1) v (fullCutoffWeight G ε) p)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) ∧
      (∫ p : ℝ × Ambient (m+1), ψ p.2*jointRadialDerivative (m+1) v (fullCutoffWeight G ε) p
        ∂((volume.restrict (Ioc (0 : ℝ) 1)).prod volume))≤(P*(2*G 2))*(∫ y, ψ y) := by
  obtain ⟨R,hR⟩ := hψCompact.isCompact.isBounded.exists_norm_le
  apply actual_spatial_radialEnvelope_budget_on_ball m v ψ hv hpos htrace P hbound hψ
    (hψ.integrable_of_hasCompactSupport hψCompact) hψ0 0 (max R 0) (le_max_right _ _) ?_ hG hε
  intro y hy
  have hyt : y∈tsupport ψ := subset_closure (show y∈Function.support ψ from hy)
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (hR y hyt).trans (le_max_left _ _)

theorem actual_spatial_radialEnvelope_iterated_budget (m : ℕ) (v ψ : Ambient (m+1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0<v x) (htrace : ∀ z, 0<hessianTrace v z)
    (P : ℝ) (hbound : ∀ z, v z≤P) (hψ : Continuous ψ) (hψCompact : HasCompactSupport ψ)
    (hψ0 : ∀ y, 0≤ψ y)
    {G : ℝ → ℝ} (hG : Relaxation.IsWeight G) {ε : ℝ} (hε : 0<ε) :
    Integrable (fun y => ψ y*(∫ r in (0 : ℝ)..1,
      deriv (fun s => radialEnvelopeFunctional (m+1) v (fullCutoffWeight G ε) s y) r)) volume ∧
      (∫ y, ψ y*(∫ r in (0 : ℝ)..1,
        deriv (fun s => radialEnvelopeFunctional (m+1) v (fullCutoffWeight G ε) s y) r))≤
          (P*(2*G 2))*(∫ y, ψ y) := by
  obtain ⟨hI,hBudget⟩ := actual_spatial_radialEnvelope_budget m v ψ hv hpos htrace P hbound hψ hψCompact hψ0 hG hε
  have hEq : (fun y => ∫ r, ψ y*jointRadialDerivative (m+1) v (fullCutoffWeight G ε) (r,y)
        ∂(volume.restrict (Ioc (0 : ℝ) 1)))=
      (fun y => ψ y*(∫ r in (0 : ℝ)..1,
        deriv (fun s => radialEnvelopeFunctional (m+1) v (fullCutoffWeight G ε) s y) r)) := by
    funext y
    rw [intervalIntegral.integral_of_le zero_le_one,integral_const_mul]
    rfl
  have hMeas := hI.integral_prod_right
  rw [hEq] at hMeas
  rw [integral_prod_symm _ hI,hEq] at hBudget
  exact ⟨hMeas,hBudget⟩

end HarmonicMeasure.Contact
