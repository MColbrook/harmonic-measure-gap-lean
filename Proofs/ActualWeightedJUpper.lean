module

public import ActualCutoffShift

@[expose] public section


/-! The literal actual weighted-j upper budget. A single finite constant is
chosen before v, so the estimate is uniform for a regularization family
with uniform natural exterior C2 bounds on the cutoff transition region.
No desired geometric integral bound is a premise. -/
noncomputable section
open Set Filter MeasureTheory
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace
namespace HarmonicMeasure.Contact

theorem actual_weighted_j_upper_budget (m : ℕ) (ψ : Ambient (m+1) → ℝ)
    (hψ : ContDiff ℝ 1 ψ) (hψCompact : HasCompactSupport ψ) (hψ0 : ∀ x,0≤ψ x)
    (U : ℝ) (hU : 0≤U) (hψU : ∀ x,|ψ x|≤U)
    {G : ℝ → ℝ} (hG : Relaxation.IsWeight G) {ε : ℝ} (hε : 0<ε) (hε1 : ε<1)
    (P a b M H : ℝ) (hP : 0<P) (ha : 0<a) (hb : 0<b) (hM : 0≤M) (hH : 0≤H) :
    ∃ C : ℝ, 0≤C ∧ ∀ (v : Ambient (m+1) → ℝ), ContDiff ℝ ∞ v →
      (∀ x,0<v x) → (∀ x,0<hessianTrace v x) → (∀ x,v x≤P) →
      (∀ x∈cutoffTransitionRegion (m+1) ψ,
        a≤v x ∧ b≤‖gradient v x‖ ∧ ‖gradient v x‖≤M ∧ ‖rawHessian v x‖≤H) →
      Integrable (fun x => ψ x*energyWeight v x*(∫ z in (0 : ℝ)..normalizedContactEndpoint m v x,
        actualRadialIntegrand m v G ε x z)) ∧
      (∫ x, ψ x*energyWeight v x*(∫ z in (0 : ℝ)..normalizedContactEndpoint m v x,
        actualRadialIntegrand m v G ε x z))≤(P*(2*G 2))*(∫ y,ψ y)+C := by
  obtain ⟨J,hJ,hj⟩ := uniform_actual_radialIntegrand_bound m hG hε P b H hP hb hH
  let E := cutoffTransitionRegion (m+1) ψ
  let D := (M^2/a)*((2*U*J)*2)
  have hD : 0≤D := by dsimp [D];positivity
  have hEcompact : IsCompact E := cutoffTransitionRegion_isCompact (m+1) ψ hψCompact
  have hEm : MeasurableSet E := hEcompact.measurableSet
  have hEfinite : (volume : Measure (Ambient (m+1))) E<⊤ := hEcompact.measure_lt_top
  let C := D*(volume E).toReal
  refine ⟨C,mul_nonneg hD ENNReal.toReal_nonneg,?_⟩
  intro v hv hpos htrace hbound hExterior
  obtain ⟨hCenter,hBudget⟩ := actual_centered_weighted_j_budget m v ψ hv hpos htrace P hbound hψ.continuous hψCompact hψ0 hG hε hε1
  let f : Ambient (m+1) → ℝ := fun x => ψ x*energyWeight v x*(∫ z in (0 : ℝ)..normalizedContactEndpoint m v x,
    actualRadialIntegrand m v G ε x z)
  let c : Ambient (m+1) → ℝ := fun x => energyWeight v x*(∫ z in (0 : ℝ)..normalizedContactEndpoint m v x,
    centeredRadialIntegrand m v ψ G ε x z)
  let e := actualCutoffShiftError m v ψ G ε
  have he (x : Ambient (m+1)) : e x=f x-c x := actualCutoffShiftError_eq_difference m v ψ hpos hψ.continuous hG hε x
  have hfm : Measurable f := (hψ.continuous.measurable.mul
    (smooth_energyWeight_continuous (m+1) v hv hpos).measurable).mul
      (actualRadialIntegral_measurable m v hv hpos hG hε)
  have hem : AEStronglyMeasurable e volume :=
    (hfm.aestronglyMeasurable.sub hCenter.aestronglyMeasurable).congr (ae_of_all _ fun x => (he x).symm)
  have heb : ∀ x,|e x|≤E.indicator (fun _ => D) x := by
    intro x
    by_cases hx : x∈E
    · rw [indicator_of_mem hx]
      obtain ⟨hva,hgb,hgM,hess⟩ := hExterior x hx
      exact actualCutoffShiftError_pointwise_bound m v ψ hpos x G ε a M U J ha hM hU hJ hva hgM hψU
        (hj v x (hpos x) (hbound x) hgb hess)
    · rw [indicator_of_notMem hx]
      change |actualCutoffShiftError m v ψ G ε x|≤0
      rw [actualCutoffShiftError_zero_outside_transition m v ψ hpos hψ x hx G ε,abs_zero]
  have hDomOn : IntegrableOn (fun _ : Ambient (m+1) => D) E volume := integrableOn_const hEfinite.ne
  have hDom : Integrable (E.indicator (fun _ : Ambient (m+1) => D)) := (integrable_indicator_iff hEm).mpr hDomOn
  have heI : Integrable e := hDom.mono' hem (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using heb x)
  have hfI : Integrable f := (heI.add hCenter).congr (ae_of_all _ fun x => by change e x+c x=f x;rw [he x];ring)
  have heBudget : (∫ x,e x)≤C := by
    have h := integral_mono_ae heI hDom (ae_of_all _ fun x => (le_abs_self (e x)).trans (heb x))
    have hEq : (∫ x,E.indicator (fun _ : Ambient (m+1) => D) x)=C := by
      rw [integral_indicator_const D hEm]
      simp only [C,Measure.real,smul_eq_mul,mul_comm]
    exact h.trans_eq hEq
  refine ⟨hfI,?_⟩
  have hEq : (∫ x,f x)=(∫ x,e x)+(∫ x,c x) := by
    rw [←integral_add heI hCenter]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by change f x=e x+c x;rw [he x];ring
  change (∫ x,f x)≤_
  rw [hEq]
  linarith

end HarmonicMeasure.Contact
