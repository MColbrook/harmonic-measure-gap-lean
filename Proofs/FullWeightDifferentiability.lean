module

public import ContinuedCutoffGamma
public import NormalizedRadiusNull
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section


/-! The cutoff weight's actual nondifferentiability set is null on the
positive axis. Its null set is transported only through the proved linear
normalized-radius coordinate and the actual contact map. -/
noncomputable section
open Set Filter MeasureTheory
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace HarmonicMeasure.Contact

theorem fullCutoffWeight_ae_differentiable {G : ℝ → ℝ} (hG : Relaxation.IsWeight G)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᵐ z : ℝ ∂volume, 0<z → DifferentiableAt ℝ (fullCutoffWeight G ε) z := by
  obtain ⟨hMono,hBound,K,hK,hLip⟩ := fullCutoffGamma_properties hG hε
  have hΓ : LipschitzOnWith ⟨K,hK⟩ (fullCutoffGamma G ε) (Ici (0 : ℝ)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    change |fullCutoffGamma G ε x-fullCutoffGamma G ε y|≤K*|x-y|
    exact hLip x hx y hy
  filter_upwards [hΓ.ae_differentiableWithinAt_of_mem (μ := volume)] with z hz hpos
  have hD : DifferentiableAt ℝ (fullCutoffGamma G ε) z :=
    (hz hpos.le).differentiableAt (Ici_mem_nhds hpos)
  have hDiv : DifferentiableAt ℝ (fun w : ℝ => fullCutoffGamma G ε w/w) z := by
    convert! hD.div differentiableAt_id hpos.ne' using 1
  have hEq : fullCutoffWeight G ε =ᶠ[𝓝 z] (fun w : ℝ => fullCutoffGamma G ε w/w) := by
    filter_upwards [Ioi_mem_nhds hpos] with w hw
    have hwpos : 0<w := hw
    unfold fullCutoffGamma
    field_simp [hwpos.ne']
  exact hDiv.congr_of_eventuallyEq hEq

theorem actual_contact_weight_differentiable_ae (m : ℕ) (v : Ambient (m+1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0<v x) (htrace : ∀ z, 0<hessianTrace v z)
    {G : ℝ → ℝ} (hG : Relaxation.IsWeight G) {ε : ℝ} (hε : 0<ε) :
    ∀ᵐ q : ℝ × Ambient (m+1) ∂((volume : Measure ℝ).prod (volume : Measure (Ambient (m+1)))),
      0<q.1 → ∃ p∈jointInteriorContactSet (m+1) v,
        jointContactMap (m+1) v p=q ∧
          DifferentiableAt ℝ (fullCutoffWeight G ε) (normalizedRadius m v p.1 p.2) := by
  let N := {z : ℝ | 0<z ∧ ¬DifferentiableAt ℝ (fullCutoffWeight G ε) z}
  have hNm : MeasurableSet N := measurableSet_Ioi.inter
    (measurableSet_of_differentiableAt ℝ (fullCutoffWeight G ε)).compl
  have hN : (volume : Measure ℝ) N=0 := by
    have h := ae_iff.mp (fullCutoffWeight_ae_differentiable hG hε)
    simpa only [N,not_imp] using h
  filter_upwards [actual_normalizedRadius_avoids_null_ae m v hv hpos htrace N hNm hN] with q hq hqr
  obtain ⟨p,hp,hpq,hpz⟩ := hq hqr
  have hz : 0<normalizedRadius m v p.1 p.2 := normalizedRadius_pos m v p.2 (hpos p.2) hp.2.1 p.1 hp.1
  refine ⟨p,hp,hpq,?_⟩
  by_contra hbad
  exact hpz ⟨hz,hbad⟩

end HarmonicMeasure.Contact
