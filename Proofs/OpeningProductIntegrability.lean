module

public import OpeningRemainderBounds
public import ParaboloidOpeningFubini
public import ParaboloidOpeningBound

@[expose] public section


/-! Absolute joint integrability after subtracting the actual trace/alpha.
Finite openings use the bounded defect; the tail uses the proved uniform
quadratic determinant remainder on the actual compact test support. -/
noncomputable section
open Filter MeasureTheory Set InnerProductSpace
open HarmonicMeasure.Reduction
open scoped Topology ContDiff InnerProductSpace
namespace HarmonicMeasure.Contact
set_option maxHeartbeats 1000000

 theorem paraboloid_opening_subtracted_prod_integrable (d : ℕ) (hd : 0<d)
    (v ψ : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) (hpos : ∀ x,0<v x)
    (hf : ∀ x,0≤hessianTrace v x) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    Integrable (fun p : ℝ × Ambient d =>
      ψ p.2*(paraboloidDefect d v p.1 p.2-hessianTrace v p.2/p.1))
      ((volume.restrict (Ioi (1 : ℝ))).prod volume) := by
  let G : ℝ × Ambient d → ℝ := fun p =>
    ψ p.2*(paraboloidDefect d v p.1 p.2-hessianTrace v p.2/p.1)
  have hψi : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hcψ
  have hψfi : Integrable (fun x => ψ x*hessianTrace v x) :=
    (hψ.continuous.mul (smooth_hessianTrace_continuous d v hv)).integrable_of_hasCompactSupport hcψ.mul_right
  obtain ⟨T,hT,hOpening⟩ := exists_opening_bound_on_test_support d hd v ψ hv hpos hcψ
  obtain ⟨C,hC,hRemainder⟩ := hessian_determinant_remainder_uniform d v hv (tsupport ψ) hcψ
  have hm : Measurable G :=
    (hψ.continuous.measurable.comp measurable_snd).mul
      ((paraboloidDefect_joint_measurable d hd v hv hpos).sub
        (((smooth_hessianTrace_continuous d v hv).measurable.comp measurable_snd).div measurable_fst))
  have hTp : 0<T := zero_lt_one.trans_le hT
  have hiInv : IntegrableOn (fun α : ℝ => α⁻¹) (Icc 1 T) :=
    (continuousOn_id.inv₀ (fun α hα => (zero_lt_one.trans_le hα.1).ne')).integrableOn_Icc
  have hFinite : Integrable G ((volume.restrict (Icc (1 : ℝ) T)).prod volume) := by
    have h := (paraboloid_opening_prod_integrable d hd v hv hpos hf ψ hψ hcψ zero_lt_one T).sub
      (hiInv.mul_prod hψfi)
    apply h.congr
    exact ae_of_all _ (fun p => by dsimp only [G,Pi.sub_apply];ring)
  have hPrefix : Integrable G ((volume.restrict (Ioc (1 : ℝ) T)).prod volume) :=
    hFinite.mono_measure (Measure.prod_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) le_rfl)
  have hPower := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ)< -1) hTp).const_mul C
  have hMajor := hPower.mul_prod hψi.abs
  have hTail : Integrable G ((volume.restrict (Ioi T)).prod volume) := by
    apply hMajor.mono' hm.aestronglyMeasurable
    have hα : ∀ᵐ p : ℝ × Ambient d ∂(volume.restrict (Ioi T)).prod volume,T<p.1 := by
      apply (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioi)).mpr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with α hα
      exact ae_of_all _ (fun _ => hα)
    filter_upwards [hα] with p hp
    by_cases hz : ψ p.2=0
    · simp [G,hz]
    have hx : p.2∈tsupport ψ := by
      by_contra hn
      exact hz (image_eq_zero_of_notMem_tsupport hn)
    have hS := mem_paraboloidAdmissible_above_opening d hd v p.2
      ((hOpening p.2 hx).trans hp.le)
    have hb := hRemainder p.2 hx p.1 (hT.trans hp.le)
    have hαp : 0<p.1 := hTp.trans hp
    change ‖ψ p.2*(paraboloidDefect d v p.1 p.2-hessianTrace v p.2/p.1)‖≤_
    simp only [paraboloidDefect,paraboloidJacobian,indicator_of_mem hS,norm_mul,Real.norm_eq_abs]
    convert mul_le_mul_of_nonneg_left hb (abs_nonneg (ψ p.2)) using 1 <;>
      simp only [Real.rpow_neg hαp.le,Real.rpow_two,div_eq_mul_inv] <;> ring
  have hMeasure : (volume : Measure ℝ).restrict (Ioi 1)=
      volume.restrict (Ioc 1 T)+volume.restrict (Ioi T) := by
    rw [← Ioc_union_Ioi_eq_Ioi hT,Measure.restrict_union Ioc_disjoint_Ioi_same measurableSet_Ioi]
  rw [hMeasure,Measure.add_prod]
  exact hPrefix.add_measure hTail

end HarmonicMeasure.Contact
