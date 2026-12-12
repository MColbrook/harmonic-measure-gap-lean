module

public import UniformCriticalHessian
public import CriticalLossDomain

@[expose] public section


/-! Full W+H small-gradient loss for an actual local C3 family with one
proved positive floor. Hessian loss reuses the checked C2 cluster/critical-set
argument; the energy term is bounded by beta^2/a on the literal bad set. -/
noncomputable section
open Filter Set MeasureTheory Metric InnerProductSpace
open HarmonicMeasure.Reduction HarmonicMeasure.Annular
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace
namespace HarmonicMeasure.Contact
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

theorem uniform_smallGradientLoss_of_uniform_C3_and_floor (d : ℕ) {J : Type*}
    (f : J → Ambient d → ℝ) (U K : Set (Ambient d))
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K⊆U)
    (hf : ∀ j,ContDiffOn ℝ 3 (f j) U) (B : ℝ) (hB : 0≤B)
    (hBound : ∀ j x,x∈U → ∀ n : ℕ,n≤3 → ‖iteratedFDeriv ℝ n (f j) x‖≤B)
    (a : ℝ) (ha : 0<a) (hFloor : ∀ j x,x∈K → a≤f j x) :
    ∀ ε : ℝ,0<ε → ∃ β : ℝ,0<β ∧ ∀ j,
      IntegrableOn (fun x => ‖rawHessian (f j) x‖+energyWeight (f j) x)
        (K∩{x : Ambient d | ‖gradient (f j) x‖<β}) ∧
      (∫ x in K∩{x : Ambient d | ‖gradient (f j) x‖<β},
        ‖rawHessian (f j) x‖+energyWeight (f j) x)≤ε := by
  letI : IsFiniteMeasure (volume.restrict K : Measure (Ambient d)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top⟩
  have hGrad (j : J) (x : Ambient d) (hx : x∈K) : ‖gradient (f j) x‖≤B := by
    change ‖(toDual ℝ (Ambient d)).symm (fderiv ℝ (f j) x)‖≤B
    rw [LinearIsometryEquiv.norm_map]
    exact (nested_derivative_norms_le_of_iterated _ x B (hBound j x (hKU hx))).2.1
  have hHess (j : J) (x : Ambient d) (hx : x∈K) : ‖rawHessian (f j) x‖≤B := by
    rw [rawHessian_norm_eq_nested d (f j) x
      (((hf j x (hKU hx)).contDiffAt (hU.mem_nhds (hKU hx))).of_le (by norm_num))]
    exact (nested_derivative_norms_le_of_iterated _ x B (hBound j x (hKU hx))).2.2.1
  intro ε hε
  obtain ⟨β₀,hβ₀,hHessLoss⟩ := uniform_smallGradientHessian_of_uniform_C3 d f U K hU hK hKU hf B hB hBound
    (ε/2) (by positivity)
  let V : ℝ := volume.real K
  have hV : 0≤V := measureReal_nonneg
  let β : ℝ := min β₀ (min 1 (ε*a/(2*(V+1))))
  have hβ : 0<β := lt_min hβ₀ (lt_min zero_lt_one (by positivity))
  have hβ0 : β≤β₀ := min_le_left _ _
  have hβ1 : β≤1 := (min_le_right _ _).trans (min_le_left _ _)
  have hβδ : β≤ε*a/(2*(V+1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hβsq : β^2≤β := by nlinarith
  have hChoice : β*(2*(V+1))≤ε*a := (le_div_iff₀ (by positivity : 0<2*(V+1))).mp hβδ
  have hWIntegral : (β^2/a)*V≤ε/2 := by
    calc
      (β^2/a)*V=(β^2*V)/a := by ring
      _≤ε/2 := (div_le_iff₀ ha).mpr (by nlinarith [mul_le_mul_of_nonneg_right hβsq hV])
  refine ⟨β,hβ,?_⟩
  intro j
  have hfj : ContDiffOn ℝ 2 (f j) U := (hf j).of_le (by norm_num)
  have hiFull := smallGradientLoss_integrableOn d (f j) U K hK hKU hfj a B B ha hB hB
    (hFloor j) (hGrad j) (hHess j) β
  have hiHess : IntegrableOn (smallGradientHessianLoss d (f j) β₀) K := by
    apply (integrable_const B).mono' (smallGradientHessian_measurable d (f j) β₀).aestronglyMeasurable
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (smallGradientHessian_nonnegative d (f j) β₀ x)]
    exact (smallGradientHessian_le_norm d (f j) β₀ x).trans (hHess j x hx)
  have hPoint (x : Ambient d) (hx : x∈K) :
      smallGradientLoss d (f j) β x≤smallGradientHessianLoss d (f j) β₀ x+β^2/a := by
    by_cases hSmall : ‖gradient (f j) x‖<β
    · have hSmall0 : ‖gradient (f j) x‖<β₀ := hSmall.trans_le hβ0
      rw [smallGradientLoss,Set.indicator_of_mem (show x∈{y : Ambient d | ‖gradient (f j) y‖<β} from hSmall),
        smallGradientHessianLoss,Set.indicator_of_mem (show x∈{y : Ambient d | ‖gradient (f j) y‖<β₀} from hSmall0)]
      have hsq : ‖gradient (f j) x‖^2≤β^2 :=
        (sq_le_sq₀ (norm_nonneg _) hβ.le).mpr hSmall.le
      have hW : energyWeight (f j) x≤β^2/a :=
        (div_le_div_of_nonneg_right hsq (ha.le.trans (hFloor j x hx))).trans
          (div_le_div_of_nonneg_left (sq_nonneg _) ha (hFloor j x hx))
      exact add_le_add le_rfl hW
    · rw [smallGradientLoss,Set.indicator_of_notMem (show x∉{y : Ambient d | ‖gradient (f j) y‖<β} from hSmall)]
      exact add_nonneg (smallGradientHessian_nonnegative d (f j) β₀ x) (by positivity)
  refine ⟨smallGradientLoss_literal_integrableOn d (f j) U K hK hKU hfj a B B ha hB hB
    (hFloor j) (hGrad j) (hHess j) β,?_⟩
  rw [←smallGradientLossIntegral_eq_literal_domain d (f j) K β]
  calc
    smallGradientLossIntegral d (f j) K β≤
        ∫ x in K,smallGradientHessianLoss d (f j) β₀ x+β^2/a := by
      apply integral_mono_ae hiFull (hiHess.add (integrable_const _))
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      exact hPoint x hx
    _=smallGradientHessianIntegral d (f j) K β₀+(β^2/a)*V := by
      rw [integral_add hiHess (integrable_const _),integral_const]
      simp only [smallGradientHessianIntegral,V,Measure.real_def,
        Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,smul_eq_mul]
      ring
    _≤ε/2+ε/2 := add_le_add (hHessLoss j) hWIntegral
    _=ε := by ring

end HarmonicMeasure.Contact
