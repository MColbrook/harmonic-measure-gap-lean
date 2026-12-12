module

public import ActualUniformMinorant

@[expose] public section


/-! Spatial integrability for every Borel minorant with linear growth.
No continuity strengthening of the paper's B0 class and no positivity of
the total weight are required. The actual compact weighted first moment
is proved before integrating a signed Borel minorant. -/
noncomputable section
open Set Filter MeasureTheory
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace
namespace HarmonicMeasure.Contact

theorem actual_weighted_firstMomentProfile_integrable (d : ℕ) (v ψ : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x,0<v x) (hψ : Continuous ψ)
    (hψCompact : HasCompactSupport ψ) (hψ0 : ∀ x,0≤ψ x) :
    Integrable (fun x => (ψ x*energyWeight v x)*(1+|curvature v x|)) := by
  have hw := cutoff_weight_integrable d v ψ hv hpos hψ hψCompact
  have hh := cutoff_weighted_curvature_abs_integrable d v ψ hv hpos hψ hψCompact hψ0
  exact (hw.add hh).congr (ae_of_all _ fun x => by change ψ x*energyWeight v x+(ψ x*energyWeight v x)*|curvature v x|=_;ring)

theorem actual_borel_minorant_numerator_integrable (d : ℕ) (v ψ : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x,0<v x) (hψ : Continuous ψ)
    (hψCompact : HasCompactSupport ψ) (hψ0 : ∀ x,0≤ψ x)
    (B : ℝ → ℝ) (hBm : Measurable B) (C : ℝ) (hC : 0≤C)
    (hB : ∀ h,|B h|≤C*(1+|h|)) :
    Integrable (fun x => (ψ x*energyWeight v x)*B (curvature v x)) := by
  have hProfile := actual_weighted_firstMomentProfile_integrable d v ψ hv hpos hψ hψCompact hψ0
  have hw : Measurable (fun x => ψ x*energyWeight v x) :=
    hψ.measurable.mul (smooth_energyWeight_continuous d v hv hpos).measurable
  have hmeas : AEStronglyMeasurable (fun x => (ψ x*energyWeight v x)*B (curvature v x)) volume :=
    (hw.mul (hBm.comp (smooth_curvature_measurable d v hv hpos))).aestronglyMeasurable
  apply (hProfile.const_mul C).mono' hmeas
  exact ae_of_all _ fun x => by
    have hwn : 0≤ψ x*energyWeight v x := mul_nonneg (hψ0 x) (pointWeight_nonnegative _ _ (hpos x))
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hwn]
    calc
      _≤(ψ x*energyWeight v x)*(C*(1+|curvature v x|)) := mul_le_mul_of_nonneg_left (hB _) hwn
      _=C*((ψ x*energyWeight v x)*(1+|curvature v x|)) := by ring

end HarmonicMeasure.Contact
