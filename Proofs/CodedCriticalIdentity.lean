module

public import CodedHeatSourceData
public import HarmonicMeasure.CriticalSet

@[expose] public section


/-! The manuscript's critical-set nullity and W*h=Hnn-f identity for the
literal root heat. Strict positivity of the actual Hessian trace proves
critical nullity for C-infinity functions; real analyticity is not needed. -/
noncomputable section
open Filter MeasureTheory Set Real
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Contact HarmonicMeasure.SelfSimilar
open scoped Topology ENNReal InnerProductSpace ContDiff NNReal
namespace HarmonicMeasure.Heat

theorem weighted_curvature_identity_ae (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x,0<v x) (htrace : ∀ x,0<hessianTrace v x) :
    ∀ᵐ x ∂volume,energyWeight v x*curvature v x=
      normalSecond (rawHessian v x) (gradient v x)-hessianTrace v x := by
  filter_upwards [gradient_ne_zero_ae_of_positive_trace d v hv htrace] with x hx
  have ha : 0<‖gradient v x‖ := norm_pos_iff.mpr hx
  have hW := pointWeight_pos (v x) (gradient v x) (hpos x) ha
  change pointWeight (v x) (gradient v x)*
    pointCurvature (v x) (gradient v x) (rawHessian v x)=_
  rw [pointCurvature,if_pos ha,mul_div_cancel₀ _ hW.ne']
  rfl

variable {I : Type*} [Fintype I] [Nonempty I]
  [TopologicalSpace I] [DiscreteTopology I] [MeasurableSpace I] [BorelSpace I]

theorem coded_root_critical_set_null
    (d : ℕ) [NeZero d] (S : SimilaritySystem I (Ambient d)) (hd : 3≤d)
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    {t : ℝ} (ht : 0<t) :
    volume {x : Ambient d | gradient (Annular.normalizedHeatVacancy d S ν [] t) x=0}=0 := by
  have hData := coded_root_heat_source_data d S hd ν hcap hE ht
  exact criticalSet_null_of_positive_trace d _ hData.1 hData.2.2.1

theorem coded_root_weighted_curvature_identity
    (d : ℕ) [NeZero d] (S : SimilaritySystem I (Ambient d)) (hd : 3≤d)
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    {t : ℝ} (ht : 0<t) :
    let v := Annular.normalizedHeatVacancy d S ν [] t
    ∀ᵐ x ∂volume,energyWeight v x*curvature v x=
      normalSecond (rawHessian v x) (gradient v x)-hessianTrace v x := by
  have hData := coded_root_heat_source_data d S hd ν hcap hE ht
  exact weighted_curvature_identity_ae d _ hData.1 hData.2.1 hData.2.2.1

end HarmonicMeasure.Heat
