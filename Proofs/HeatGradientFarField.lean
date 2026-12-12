module

public import RadialSourceAtInfinity
public import HeatGradientConstant
public import HeatTailGradientSource
public import HeatVacancyEnergy
public import NewtonianCanonical

@[expose] public section


/-! Literal fixed-time gradient expansion at spatial infinity, including the
canonical capacitary specialization of manuscript lines238-243. Every gradient,
heat-tail, measure and surface constant is the actual previously defined object.
The point-source Gamma limit and compact-source uniform shift argument discharge
the asymptotic; it is not assumed. -/
noncomputable section
open Filter MeasureTheory Set Real
open scoped Topology
namespace HarmonicMeasure.Heat
open HarmonicMeasure.Reduction HarmonicMeasure.Potential

theorem regularizedPotential_gradient_norm_at_infinity (d : ℕ) (hd : 3≤d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ=0)
    {t : ℝ} (ht : 0<t) :
    Tendsto (fun x : Ambient d => ‖x‖^(d-1)*
      ‖gradient (fun z => (regularizedPotential d μ t z).toReal) x‖)
      (cocompact (Ambient d)) (𝓝 (μ.real univ/newtonianSphereArea d)) := by
  have h := radial_source_norm_at_infinity d (by omega) μ K hK hμ
    (regularizedGradientScalar d t) (regularizedGradientScalar_continuous d hd ht)
    (-(newtonianSphereArea d)⁻¹) (regularizedGradientScalar_limit_sphereArea d hd ht.le)
  have he (x : Ambient d) :
      (∫ y,regularizedGradientScalar d t ‖x-y‖ • (x-y) ∂μ)=
        gradient (fun z => (regularizedPotential d μ t z).toReal) x :=
    (gradient_regularizedPotential_source_integral d hd μ ht K hK hμ x).symm
  simp_rw [he] at h
  have hA : 0≤newtonianSphereArea d := ENNReal.toReal_nonneg
  simpa only [abs_neg,abs_of_nonneg (inv_nonneg.mpr hA),div_eq_mul_inv,mul_comm] using h

theorem vacancy_gradient_norm_at_infinity (d : ℕ) (hd : 3≤d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ=0)
    {t : ℝ} (ht : 0<t) :
    Tendsto (fun x : Ambient d => ‖x‖^(d-1)*‖gradient (vacancy d μ t) x‖)
      (cocompact (Ambient d)) (𝓝 (μ.real univ/newtonianSphereArea d)) := by
  rw [gradient_vacancy_eq_neg_gradient_regularizedPotential d hd μ K hK hμ ht]
  simpa only [Pi.neg_apply,norm_neg] using
    regularizedPotential_gradient_norm_at_infinity d hd μ K hK hμ ht

theorem canonical_capacitary_gradient_norm_at_infinity
    (d : ℕ) (hd : 3≤d) (K : Set (Ambient d)) (hK : IsCompact K)
    {t : ℝ} (ht : 0<t) :
    Tendsto (fun x : Ambient d => ‖x‖^(d-1)*
      ‖gradient (vacancy d (canonicalCapacitaryMeasure d hd K hK) t) x‖)
      (cocompact (Ambient d))
      (𝓝 ((newtonianCapacityOn d K).toReal/newtonianSphereArea d)) := by
  obtain ⟨g,hfinite,_hregular,hs,_hgmass,hmass,_hrest⟩ :=
    canonicalCapacitaryMeasure_source_data d hd K hK
  let _ := hfinite
  have h := vacancy_gradient_norm_at_infinity d hd
    (canonicalCapacitaryMeasure d hd K hK) K hK hs ht
  simpa only [Measure.real_def,hmass] using h

theorem newtonianSphereArea_pos (d : ℕ) (hd : 1≤d) :
    0<newtonianSphereArea d := by
  have hv : 0<(volume (Metric.ball (0 : Ambient d) 1)).toReal :=
    lt_of_le_of_ne ENNReal.toReal_nonneg
      (ENNReal.toReal_ne_zero.mpr
        ⟨(unitBall_volume_pos d).ne',unitBall_volume_ne_top d⟩).symm
  unfold newtonianSphereArea
  rw [Measure.toSphere_real_apply_univ]
  simp only [finrank_euclideanSpace_fin,Measure.real_def]
  exact mul_pos (by exact_mod_cast (show 0<d by omega)) hv

theorem canonical_capacitary_gradient_asymptotic
    (d : ℕ) (hd : 3≤d) (K : Set (Ambient d)) (hK : IsCompact K)
    (hcap : newtonianCapacityOn d K≠0) {t : ℝ} (ht : 0<t) :
    Tendsto (fun x : Ambient d =>
      ‖gradient (vacancy d (canonicalCapacitaryMeasure d hd K hK) t) x‖ /
        (((newtonianCapacityOn d K).toReal/newtonianSphereArea d)*
          ‖x‖^(1-(d : ℝ)))) (cocompact (Ambient d)) (𝓝 1) := by
  obtain ⟨g,hfinite,_hregular,_hs,_hgmass,hmass,_hrest⟩ :=
    canonicalCapacitaryMeasure_source_data d hd K hK
  let _ := hfinite
  have hCfin : newtonianCapacityOn d K≠⊤ := by
    rw [←hmass]
    exact measure_ne_top _ _
  have hCap : 0<(newtonianCapacityOn d K).toReal :=
    lt_of_le_of_ne ENNReal.toReal_nonneg
      (ENNReal.toReal_ne_zero.mpr ⟨hcap,hCfin⟩).symm
  let C := (newtonianCapacityOn d K).toReal/newtonianSphereArea d
  have hC : 0<C := div_pos hCap (newtonianSphereArea_pos d (by omega))
  have hlim : Tendsto (fun x : Ambient d =>
      (‖x‖^(d-1)*‖gradient (vacancy d (canonicalCapacitaryMeasure d hd K hK) t) x‖)/C)
      (cocompact (Ambient d)) (𝓝 1) := by
    have h := (canonical_capacitary_gradient_norm_at_infinity d hd K hK ht).div_const C
    change Tendsto _ _ (𝓝 (C/C)) at h
    simpa only [div_self hC.ne'] using h
  have hexp : 1-(d : ℝ) = -((d-1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1≤d)]
    norm_num
  have he (x : Ambient d) :
      ‖gradient (vacancy d (canonicalCapacitaryMeasure d hd K hK) t) x‖/
        (C*‖x‖^(1-(d : ℝ))) =
      (‖x‖^(d-1)*‖gradient (vacancy d (canonicalCapacitaryMeasure d hd K hK) t) x‖)/C := by
    rw [hexp,Real.rpow_neg (norm_nonneg x),Real.rpow_natCast,
      div_mul_eq_div_div,div_inv_eq_mul]
    ring
  exact hlim.congr' (Eventually.of_forall (fun x => (he x).symm))

end HarmonicMeasure.Heat
