module

public import WeightedLogIdentity
public import LogarithmicRates

@[expose] public section


/-! The extended gradient logarithm takes value infinity at critical points.
The literal positive-Laplacian critical-set theorem proves the fixed-time
integral identity; no moving-point critical-null assumption is used. -/
noncomputable section
open Filter MeasureTheory Set Real
open HarmonicMeasure.Reduction
open scoped Topology ENNReal InnerProductSpace ContDiff
namespace HarmonicMeasure.Heat

theorem eventually_real_lower_of_ofReal_liminf {ι : Type*} {l : Filter ι}
    {A : ι → ℝ} {a : ℝ} (hn : ∀ᶠ i in l,0≤A i)
    (hlower : ENNReal.ofReal a≤liminf (fun i => ENNReal.ofReal (A i)) l) :
    ∀ ε : ℝ,0<ε → ∀ᶠ i in l,a-ε≤A i := by
  intro ε hε
  by_cases ha : a-ε≤0
  · exact hn.mono fun i hi => ha.trans hi
  · have hpos : 0<a-ε := lt_of_not_ge ha
    have hlt : ENNReal.ofReal (a-ε)<ENNReal.ofReal a := by
      apply (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top).mp
      rw [ENNReal.toReal_ofReal hpos.le,ENNReal.toReal_ofReal (by linarith : 0≤a)]
      linarith
    filter_upwards [hn,eventually_lt_of_lt_liminf (hlt.trans_le hlower)] with i hi hlt
    exact (ENNReal.ofReal_le_ofReal_iff hi).mp hlt.le

theorem measurable_weighted_shifted_gradient_profile (d : ℕ) (v ψ : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (hψ : Measurable ψ) (L B : ℝ) :
    Measurable (fun x => ENNReal.ofReal (ψ x)*shiftedLogProfile L B ‖gradient v x‖) :=
  hψ.ennreal_ofReal.mul ((shiftedLogProfile_measurable L B).comp
    (smooth_gradient d v hv).continuous.norm.measurable)

theorem extended_log_gradient_integral (d : ℕ) (v ψ : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (htrace : ∀ x,0<hessianTrace v x)
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) (hψn : ∀ x,0≤ψ x)
    (L G : ℝ) (hL : 0<L) (hG : 0<G) (hg : ∀ x,‖gradient v x‖≤G) :
    0≤((Real.log G)*(∫ x,ψ x*hessianTrace v x)-
      (∫ x,ψ x*(Real.log ‖gradient v x‖*hessianTrace v x)))/L ∧
      (∫⁻ x,ENNReal.ofReal (ψ x)*shiftedLogProfile L (Real.log G) ‖gradient v x‖*
        ENNReal.ofReal (hessianTrace v x))=
      ENNReal.ofReal (((Real.log G)*(∫ x,ψ x*hessianTrace v x)-
        (∫ x,ψ x*(Real.log ‖gradient v x‖*hessianTrace v x)))/L) := by
  let A : Ambient d → ℝ := fun x => ψ x*((Real.log G-Real.log ‖gradient v x‖)/L)*hessianTrace v x
  have hψf : Integrable (fun x => ψ x*hessianTrace v x) :=
    (hψ.continuous.mul (smooth_hessianTrace_continuous d v hv)).integrable_of_hasCompactSupport hcψ.mul_right
  have hlog := (HarmonicMeasure.Contact.weighted_log_gradient_identity d v ψ hv htrace hψ hcψ hψn).1
  have hAeq : A=(fun x => ((Real.log G)*(ψ x*hessianTrace v x)-
      ψ x*(Real.log ‖gradient v x‖*hessianTrace v x))/L) := by
    funext x
    dsimp [A]
    ring
  have hA : Integrable A := by
    rw [hAeq]
    exact ((hψf.const_mul (Real.log G)).sub hlog).div_const L
  have hpoint : ∀ᵐ x : Ambient d ∂volume,
      0≤A x ∧ ENNReal.ofReal (ψ x)*shiftedLogProfile L (Real.log G) ‖gradient v x‖*
        ENNReal.ofReal (hessianTrace v x)=ENNReal.ofReal (A x) := by
    filter_upwards [HarmonicMeasure.Contact.gradient_ne_zero_ae_of_positive_trace d v hv htrace] with x hx
    have hgpos : 0<‖gradient v x‖ := norm_pos_iff.mpr hx
    have hfrac : 0≤(Real.log G-Real.log ‖gradient v x‖)/L :=
      div_nonneg (sub_nonneg.mpr (Real.log_le_log hgpos (hg x))) hL.le
    have hmul : 0≤ψ x*((Real.log G-Real.log ‖gradient v x‖)/L) := mul_nonneg (hψn x) hfrac
    refine ⟨mul_nonneg hmul (htrace x).le,?_⟩
    rw [shiftedLogProfile,if_neg hgpos.ne']
    rw [←ENNReal.ofReal_mul (hψn x),←ENNReal.ofReal_mul hmul]
  have hAn : ∀ᵐ x : Ambient d ∂volume,0≤A x := hpoint.mono fun x hx => hx.1
  have hInt : (∫ x,A x)=((Real.log G)*(∫ x,ψ x*hessianTrace v x)-
      (∫ x,ψ x*(Real.log ‖gradient v x‖*hessianTrace v x)))/L := by
    rw [hAeq,integral_div,integral_sub (hψf.const_mul _) hlog,integral_const_mul]
  refine ⟨?_,?_⟩
  · rw [←hInt]
    exact integral_nonneg_of_ae hAn
  · rw [lintegral_congr_ae (hpoint.mono fun x hx => hx.2),
      ←ofReal_integral_eq_lintegral_ofReal hA hAn,hInt]

end HarmonicMeasure.Heat
