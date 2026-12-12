module

public import NewtonianOffSource
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section


/-! Strict radial decrease of the literal Newtonian potential outside a carried
half-unit-ball probability source. The derivative is the actual compact-source
Bochner integral. Reuses Mathlib/Patrick Massot differentiation and the attributed
MIT Akman radial derivative proved in NewtonianClassical. -/
noncomputable section
open Filter Set MeasureTheory Metric InnerProductSpace
open scoped ENNReal NNReal Topology ContDiff
namespace HarmonicMeasure.Potential
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

theorem cutNewtonianPotential_radial_derivative_negative (d : ℕ) (hd : 3≤d)
    (μ : Measure (Euclidean d)) [IsProbabilityMeasure μ]
    (K : Set (Euclidean d)) (hK : IsCompact K) (hμ : μ Kᶜ=0)
    (hHalf : K⊆closedBall (0 : Euclidean d) (1/2))
    (x : Euclidean d) (hx : 1≤‖x‖) :
    fderiv ℝ (cutNewtonianPotential d (1/16) μ) x x<0 := by
  let F : Euclidean d × Euclidean d → ℝ :=
    fun p => cutNewtonianProfile d (1/16) (p.1-p.2)
  have hF : ContDiff ℝ 1 F :=
    ((cutNewtonianProfile_contDiff d (by norm_num : (0 : ℝ)<1/16)).comp
      (contDiff_fst.sub contDiff_snd)).of_le (by simp)
  have hG : Continuous (HarmonicMeasure.firstPartial F) :=
    (hF.continuous_fderiv (by simp)).clm_comp continuous_const
  have hGi : Integrable (fun y => HarmonicMeasure.firstPartial F (x,y)) μ :=
    HarmonicMeasure.integrable_continuous_of_compact_carried μ K hK hμ
      (hG.comp (continuous_const.prodMk continuous_id))
  have hder := HarmonicMeasure.hasFDerivAt_integral_of_compact_carried μ K hK hμ hF x
  have hEq : fderiv ℝ (cutNewtonianPotential d (1/16) μ) x x=
      ∫ y,(HarmonicMeasure.firstPartial F (x,y)) x ∂μ := by
    change fderiv ℝ (fun z => ∫ y,F (z,y) ∂μ) x x=_
    rw [hder.fderiv,ContinuousLinearMap.integral_apply hGi]
  have hnegative : ∀ y∈K,(HarmonicMeasure.firstPartial F (x,y)) x<0 := by
    intro y hy
    have hyN : ‖y‖≤(1/2 : ℝ) := by simpa only [mem_closedBall,dist_zero_right] using hHalf hy
    have hxy : (1/8 : ℝ)<‖x-y‖ := by
      have ht := norm_add_le (x-y) y
      have he : x-y+y=x := by abel
      rw [he] at ht
      linarith
    have hxy0 : x-y≠0 := norm_ne_zero_iff.mp (by linarith : ‖x-y‖≠0)
    have hevent : (fun z : Euclidean d => cutNewtonianProfile d (1/16) (z-y))=ᶠ[𝓝 x]
        (fun z => newtonianFundamental d (z-y)) := by
      have hev : ∀ᶠ z : Euclidean d in 𝓝 x,(1/8 : ℝ)<‖z-y‖ :=
        ((continuous_id.sub continuous_const).norm.continuousAt).eventually (Ioi_mem_nhds hxy)
      filter_upwards [hev] with z hz
      exact cutNewtonianProfile_eq_outer d (by norm_num) (z-y) (by linarith)
    have hin : HasFDerivAt (fun z : Euclidean d => (z,y)) (ContinuousLinearMap.inl ℝ (Euclidean d) (Euclidean d)) x := by
      convert (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x) using 1 <;> ext z <;> rfl
    have hp := (hF.differentiable_one (x,y)).hasFDerivAt.comp x hin
    have hn : HasFDerivAt (fun z : Euclidean d => newtonianFundamental d (z-y))
        (toDual ℝ (Euclidean d) (((newtonianCoefficient d).toReal*(2-(d : ℝ))*
          ‖x-y‖^(-(d : ℝ))) • (x-y))) x := by
      simpa only [Function.comp_def,id_eq,ContinuousLinearMap.comp_id] using
        (hasGradientAt_newtonianFundamental d hxy0).hasFDerivAt.comp x
          ((hasFDerivAt_id x).sub_const y)
    have hpartial : HarmonicMeasure.firstPartial F (x,y)=
        fderiv ℝ (fun z : Euclidean d => newtonianFundamental d (z-y)) x := by
      exact hp.fderiv.symm.trans hevent.fderiv_eq
    rw [hpartial,hn.fderiv]
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.id_apply,ContinuousLinearMap.zero_apply,sub_zero,toDual_apply_apply,
      real_inner_smul_left]
    have hinner : 0 < inner ℝ (x-y) x := by
      rw [inner_sub_left,real_inner_self_eq_norm_sq]
      have hi := real_inner_le_norm y x
      have hm := mul_le_mul_of_nonneg_right hyN (norm_nonneg x)
      nlinarith [norm_nonneg x]
    have hc : 0<(newtonianCoefficient d).toReal :=
      ENNReal.toReal_pos (ne_of_gt (newtonianCoefficient_pos d)) (newtonianCoefficient_ne_top d hd)
    have hdim : 2-(d : ℝ)<0 := by exact_mod_cast (show (2 : ℤ)-(d : ℤ)<0 by omega)
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hc hdim)
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr hxy0) _)) hinner
  have hPos : ∀ᵐ y ∂μ,0< -((HarmonicMeasure.firstPartial F (x,y)) x) := by
    filter_upwards [show ∀ᵐ y ∂μ,y∈K from ae_iff.mpr hμ] with y hy
    exact neg_pos.mpr (hnegative y hy)
  have hi : Integrable (fun y => -((HarmonicMeasure.firstPartial F (x,y)) x)) μ :=
    ((ContinuousLinearMap.apply ℝ ℝ x).integrable_comp hGi).neg
  have hs : Function.support (fun y => -((HarmonicMeasure.firstPartial F (x,y)) x))=ᵐ[μ]Set.univ := by
    filter_upwards [hPos] with y hy
    simp only [Set.mem_univ,Function.mem_support]
    simp [ne_of_gt hy]
  have hInt : 0<∫ y,-((HarmonicMeasure.firstPartial F (x,y)) x) ∂μ :=
    (integral_pos_iff_support_of_nonneg_ae (hPos.mono fun _ hy => hy.le) hi).mpr
      (by rw [measure_congr hs];simp)
  rw [hEq]
  simpa only [integral_neg,neg_pos] using hInt

end HarmonicMeasure.Potential
