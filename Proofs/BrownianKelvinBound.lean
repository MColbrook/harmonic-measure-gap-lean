module

public import BrownianKelvinHarmonic
public import BrownianScaledHarnack
public import BrownianSphereMeanIntegral

@[expose] public section


/-! A genuine dimension-only uniform bound for the actual Kelvin hitting
function on the punctured unit ball. It follows from actual exterior
Harnack comparison and exact ordinary-sphere averaging, including targets
of zero capacitary mass. No removable extension or far-field asymptotic is
assumed. -/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory Metric InnerProductSpace
open HarmonicMeasure.Reduction
open scoped Topology ContDiff RealInnerProductSpace ENNReal
namespace HarmonicMeasure.Potential

theorem kelvinWeight_mul_sphereLevel (d : ℕ) (hd : 3≤d) {x : Euclidean d} (hx : x≠0) :
    kelvinWeight d x*(newtonianSphereLevel d ‖x‖⁻¹).toReal=(newtonianCoefficient d).toReal := by
  have he : 2-(d : ℝ)=-((d-2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 2≤d)]
    norm_num
  rw [kelvinWeight,he,Real.rpow_neg (norm_nonneg x),Real.rpow_natCast,
    newtonianSphereLevel,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (norm_nonneg x)),inv_pow,div_inv_eq_mul]
  have hn : ‖x‖^(d-2)≠0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hx)
  field_simp

end HarmonicMeasure.Potential
namespace HarmonicMeasure.Heat
open Potential

theorem exists_uniform_kelvin_hitting_bound (d : ℕ) (hd : 3≤d) :
    ∃ C : ℝ,1≤C ∧ ∀ (K : Set (Ambient d)) (hK : IsCompact K),
      K⊆closedBall (0 : Ambient d) (1/2) →
      ∀ (A : Set (Ambient d)),MeasurableSet A → ∀ (x : Ambient d),x≠0 → ‖x‖<1 →
      0≤kelvinTransform d (hittingProbability d Kᶜ hK.isClosed.isOpen_compl A) x ∧
      kelvinTransform d (hittingProbability d Kᶜ hK.isClosed.isOpen_compl A) x≤
        C*(newtonianCoefficient d).toReal*(canonicalCapacitaryMeasure d hd K hK).real A := by
  obtain ⟨C,hC,hScale⟩ := exists_hittingProbability_scaledSphere_comparison_constant d hd
  refine ⟨C,hC,?_⟩
  intro K hK hHalf A hA x hx hnorm
  let R := ‖x‖⁻¹
  have hRp : 0<R := inv_pos.mpr (norm_pos_iff.mpr hx)
  have hR1 : 1<R := (one_lt_inv₀ (norm_pos_iff.mpr hx)).mpr hnorm
  have hKball : K⊆ball (0 : Ambient d) R := by
    intro y hy
    have hb := mem_closedBall_zero_iff.mp (hHalf hy)
    exact mem_ball_zero_iff.mpr (by linarith)
  have hAnn : {z : Ambient d | R/2<dist z 0 ∧ dist z 0<2*R}⊆Kᶜ := by
    intro z hz hzK
    have hb := mem_closedBall_zero_iff.mp (hHalf hzK)
    have hl : R/2<‖z‖ := by simpa only [dist_zero_right] using hz.1
    linarith
  let θ := translatedUniformSphereMeasure d (by omega) 0 R
  let f := hittingProbability d Kᶜ hK.isClosed.isOpen_compl A
  have hf : Integrable f θ := hittingProbability_integrable d _ _ A hA θ
  have hPoint : unitInversion d x∈sphere (0 : Ambient d) R :=
    mem_sphere_zero_iff_norm.mpr (norm_unitInversion d x)
  have hMean := integral_comparison_of_uniform_comparison θ (sphere (0 : Ambient d) R)
    (translatedUniformSphereMeasure_carried d (by omega) 0 hRp) f hf C
    (hScale 0 R hRp Kᶜ hK.isClosed.isOpen_compl hAnn A hA) (unitInversion d x) hPoint
  have hHit : f (unitInversion d x)≤C*(newtonianSphereLevel d R*canonicalCapacitaryMeasure d hd K hK A).toReal := by
    rw [←integral_hittingProbability_translatedUniformSphere d hd K hK 0 hRp hKball A hA]
    exact hMean.2
  refine ⟨kelvinTransform_nonneg d _ (fun y=>(hittingProbability_bounds d _ _ A y).1) x,?_⟩
  change kelvinWeight d x*f (unitInversion d x)≤_
  calc
    _ ≤ kelvinWeight d x*(C*(newtonianSphereLevel d R*canonicalCapacitaryMeasure d hd K hK A).toReal) :=
      mul_le_mul_of_nonneg_left hHit (Real.rpow_nonneg (norm_nonneg x) _)
    _ = C*(kelvinWeight d x*(newtonianSphereLevel d R).toReal)*(canonicalCapacitaryMeasure d hd K hK A).toReal := by
      rw [ENNReal.toReal_mul]
      ring
    _ = _ := by rw [kelvinWeight_mul_sphereLevel d hd hx];rfl

end HarmonicMeasure.Heat
