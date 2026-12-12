module

public import LocalHessianCritical

@[expose] public section


/-! Actual small-gradient Hessian/energy loss under local C2 convergence.
At a critical point of the limiting function the actual Hessian vanishes
almost everywhere; at a noncritical point the shrinking indicator vanishes.
A genuine finite-measure dominated-convergence argument yields the loss. -/
noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace
namespace HarmonicMeasure.Contact

def smallGradientLoss (d : ℕ) (v : Ambient d → ℝ) (β : ℝ) (x : Ambient d) : ℝ :=
  {y : Ambient d | ‖gradient v y‖<β}.indicator (fun y => ‖rawHessian v y‖+energyWeight v y) x

def smallGradientLossIntegral (d : ℕ) (v : Ambient d → ℝ) (K : Set (Ambient d)) (β : ℝ) : ℝ :=
  ∫ x in K,smallGradientLoss d v β x

theorem smallGradientLoss_aestronglyMeasurable (d : ℕ) (v : Ambient d → ℝ)
    (U K : Set (Ambient d)) (hK : IsCompact K) (hKU : K⊆U)
    (hv : ContDiffOn ℝ 2 v U) (β : ℝ) :
    AEStronglyMeasurable (smallGradientLoss d v β) (volume.restrict K) := by
  have hg := arbitrary_gradient_measurable d v
  have hN : Measurable (fun x => ‖gradient v x‖^2) := by fun_prop
  have hvK : AEStronglyMeasurable v (volume.restrict K) :=
    (hv.continuousOn.mono hKU).aestronglyMeasurable hK.measurableSet
  have hW : AEStronglyMeasurable (energyWeight v) (volume.restrict K) := by
    convert! (hN.aemeasurable.div hvK.aemeasurable).aestronglyMeasurable using 1
  exact ((arbitrary_rawHessian_norm_measurable d v).aestronglyMeasurable.add hW).indicator
    (measurableSet_lt hg.norm measurable_const)

theorem smallGradientLoss_nonnegative (d : ℕ) (v : Ambient d → ℝ) (β : ℝ)
    (x : Ambient d) (hpos : 0<v x) : 0≤smallGradientLoss d v β x := by
  by_cases hx : ‖gradient v x‖<β
  · simp only [smallGradientLoss,indicator_of_mem (show x∈{y : Ambient d | ‖gradient v y‖<β} from hx)]
    exact add_nonneg (norm_nonneg _) (pointWeight_nonnegative _ _ hpos)
  · simp [smallGradientLoss,hx]

theorem smallGradientLoss_le_uniform_bound (d : ℕ) (v : Ambient d → ℝ) (β : ℝ)
    (x : Ambient d) (a M H : ℝ) (ha : 0<a) (hM : 0≤M) (hH : 0≤H)
    (hva : a≤v x) (hGrad : ‖gradient v x‖≤M) (hHess : ‖rawHessian v x‖≤H) :
    smallGradientLoss d v β x≤H+M^2/a := by
  by_cases hx : ‖gradient v x‖<β
  · rw [smallGradientLoss,indicator_of_mem (show x∈{y : Ambient d | ‖gradient v y‖<β} from hx)]
    have hsq := (sq_le_sq₀ (norm_nonneg (gradient v x)) hM).mpr hGrad
    have hW : energyWeight v x≤M^2/a :=
      (div_le_div_of_nonneg_right hsq (ha.le.trans hva)).trans
        (div_le_div_of_nonneg_left (sq_nonneg _) ha hva)
    exact add_le_add hHess hW
  · rw [smallGradientLoss,indicator_of_notMem (show x∉{y : Ambient d | ‖gradient v y‖<β} from hx)]
    positivity

theorem smallGradientLoss_tendsto_zero_of_local_C2_convergence (d : ℕ)
    (v : ℕ → Ambient d → ℝ) (v₀ : Ambient d → ℝ) (U K : Set (Ambient d))
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K⊆U)
    (hv : ∀ n,ContDiffOn ℝ 2 (v n) U) (hv₀ : ContDiffOn ℝ 2 v₀ U)
    (a M H : ℝ) (ha : 0<a) (hM : 0≤M) (hH : 0≤H)
    (hLower : ∀ n x,x∈K → a≤v n x)
    (hGradBound : ∀ n x,x∈K → ‖gradient (v n) x‖≤M)
    (hHessBound : ∀ n x,x∈K → ‖rawHessian (v n) x‖≤H)
    (hGrad : ∀ x∈K,Tendsto (fun n => gradient (v n) x) atTop (𝓝 (gradient v₀ x)))
    (hHess : ∀ x∈K,Tendsto (fun n => rawHessian (v n) x) atTop (𝓝 (rawHessian v₀ x)))
    (β : ℕ → ℝ) (hβ : Tendsto β atTop (𝓝 0)) :
    Tendsto (fun n => smallGradientLossIntegral d (v n) K (β n)) atTop (𝓝 0) := by
  let μ : Measure (Ambient d) := volume.restrict K
  have hμ : IsFiniteMeasure μ := ⟨by simpa only [μ,Measure.restrict_apply_univ] using hK.measure_lt_top⟩
  letI := hμ
  have hCrit := ae_rawHessian_zero_on_critical_compact d v₀ U K hU hK hKU hv₀
  have hPoint : ∀ᵐ x ∂μ,Tendsto (fun n => smallGradientLoss d (v n) (β n) x) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_of_ae hCrit,ae_restrict_mem hK.measurableSet] with x hxCrit hxK
    by_cases hg₀ : gradient v₀ x=0
    · have hH₀ : rawHessian v₀ x=0 := hxCrit hxK hg₀
      have hgLim : Tendsto (fun n => ‖gradient (v n) x‖) atTop (𝓝 0) := by simpa [hg₀] using (hGrad x hxK).norm
      have hHLim : Tendsto (fun n => ‖rawHessian (v n) x‖) atTop (𝓝 0) := by simpa [hH₀] using (hHess x hxK).norm
      have hUpLim : Tendsto (fun n => ‖rawHessian (v n) x‖+‖gradient (v n) x‖^2/a) atTop (𝓝 0) := by
        simpa using hHLim.add ((hgLim.pow 2).div_const a)
      apply squeeze_zero (fun n => smallGradientLoss_nonnegative d (v n) (β n) x (ha.trans_le (hLower n x hxK))) _ hUpLim
      intro n
      by_cases hxβ : ‖gradient (v n) x‖<β n
      · rw [smallGradientLoss,indicator_of_mem (show x∈{y : Ambient d | ‖gradient (v n) y‖<β n} from hxβ)]
        change ‖rawHessian (v n) x‖+‖gradient (v n) x‖^2/v n x≤‖rawHessian (v n) x‖+‖gradient (v n) x‖^2/a
        exact add_le_add le_rfl (div_le_div_of_nonneg_left (sq_nonneg ‖gradient (v n) x‖) ha (hLower n x hxK))
      · rw [smallGradientLoss,indicator_of_notMem (show x∉{y : Ambient d | ‖gradient (v n) y‖<β n} from hxβ)]
        positivity
    · have hgpos : 0<‖gradient v₀ x‖ := norm_pos_iff.mpr hg₀
      have hβsmall := (tendsto_order.mp hβ).2 (‖gradient v₀ x‖/2) (half_pos hgpos)
      have hgLarge := (tendsto_order.mp (hGrad x hxK).norm).1 (‖gradient v₀ x‖/2) (half_lt_self hgpos)
      apply tendsto_const_nhds.congr'
      filter_upwards [hβsmall,hgLarge] with n hnβ hng
      have hxβ : ¬‖gradient (v n) x‖<β n := not_lt.mpr (hnβ.trans hng).le
      simp [smallGradientLoss,hxβ]
  have hLim : Tendsto (fun n => ∫ x,smallGradientLoss d (v n) (β n) x ∂μ) atTop (𝓝 (∫ _x, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => H+M^2/a)
    · exact Eventually.of_forall fun n => smallGradientLoss_aestronglyMeasurable d (v n) U K hK hKU (hv n) (β n)
    · apply Eventually.of_forall
      intro n
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hxK
      rw [Real.norm_eq_abs,abs_of_nonneg (smallGradientLoss_nonnegative d (v n) (β n) x (ha.trans_le (hLower n x hxK)))]
      exact smallGradientLoss_le_uniform_bound d (v n) (β n) x a M H ha hM hH
        (hLower n x hxK) (hGradBound n x hxK) (hHessBound n x hxK)
    · exact integrable_const _
    · exact hPoint
  simpa only [smallGradientLossIntegral,μ,integral_zero] using hLim

end HarmonicMeasure.Contact
