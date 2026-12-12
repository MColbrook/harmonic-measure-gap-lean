module

public import CompactCriticalFamily

@[expose] public section


/-! Literal annular-domain and integrability versions of the actual loss.
Every Bochner integral is supported by proved signed integrability; the
indicator formulation is identified with K intersect {|grad v|<beta}. -/
noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace
namespace HarmonicMeasure.Contact

theorem smallGradientLoss_integrableOn (d : ℕ) (v : Ambient d → ℝ)
    (U K : Set (Ambient d)) (hK : IsCompact K) (hKU : K⊆U) (hv : ContDiffOn ℝ 2 v U)
    (a M H : ℝ) (ha : 0<a) (hM : 0≤M) (hH : 0≤H)
    (hLower : ∀ x∈K,a≤v x) (hGrad : ∀ x∈K,‖gradient v x‖≤M)
    (hHess : ∀ x∈K,‖rawHessian v x‖≤H) (β : ℝ) :
    IntegrableOn (smallGradientLoss d v β) K volume := by
  letI : IsFiniteMeasure (volume.restrict K : Measure (Ambient d)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top⟩
  apply (integrable_const (H+M^2/a)).mono' (smallGradientLoss_aestronglyMeasurable d v U K hK hKU hv β)
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (smallGradientLoss_nonnegative d v β x (ha.trans_le (hLower x hx)))]
  exact smallGradientLoss_le_uniform_bound d v β x a M H ha hM hH (hLower x hx) (hGrad x hx) (hHess x hx)

theorem smallGradientLossIntegral_eq_literal_domain (d : ℕ) (v : Ambient d → ℝ)
    (K : Set (Ambient d)) (β : ℝ) :
    smallGradientLossIntegral d v K β=
      ∫ x in K∩{y : Ambient d | ‖gradient v y‖<β},‖rawHessian v x‖+energyWeight v x := by
  have hS : MeasurableSet {y : Ambient d | ‖gradient v y‖<β} :=
    measurableSet_lt (arbitrary_gradient_measurable d v).norm measurable_const
  unfold smallGradientLossIntegral smallGradientLoss
  rw [integral_indicator hS,Measure.restrict_restrict hS,inter_comm]

theorem smallGradientLoss_literal_integrableOn (d : ℕ) (v : Ambient d → ℝ)
    (U K : Set (Ambient d)) (hK : IsCompact K) (hKU : K⊆U) (hv : ContDiffOn ℝ 2 v U)
    (a M H : ℝ) (ha : 0<a) (hM : 0≤M) (hH : 0≤H)
    (hLower : ∀ x∈K,a≤v x) (hGrad : ∀ x∈K,‖gradient v x‖≤M)
    (hHess : ∀ x∈K,‖rawHessian v x‖≤H) (β : ℝ) :
    IntegrableOn (fun x => ‖rawHessian v x‖+energyWeight v x)
      (K∩{y : Ambient d | ‖gradient v y‖<β}) volume := by
  have hS : MeasurableSet {y : Ambient d | ‖gradient v y‖<β} :=
    measurableSet_lt (arbitrary_gradient_measurable d v).norm measurable_const
  have hi := smallGradientLoss_integrableOn d v U K hK hKU hv a M H ha hM hH hLower hGrad hHess β
  change Integrable ({y : Ambient d | ‖gradient v y‖<β}.indicator (fun x => ‖rawHessian v x‖+energyWeight v x)) (volume.restrict K) at hi
  rw [integrable_indicator_iff hS] at hi
  change Integrable (fun x => ‖rawHessian v x‖+energyWeight v x) ((volume.restrict K).restrict {y : Ambient d | ‖gradient v y‖<β}) at hi
  rw [Measure.restrict_restrict hS,inter_comm] at hi
  exact hi

universe u
variable {Θ : Type u} [MetricSpace Θ] [CompactSpace Θ]

theorem compact_local_C2_family_uniform_loss_literal (d : ℕ) (F : Θ → Ambient d → ℝ)
    (U K : Set (Ambient d)) (hU : IsOpen U) (hK : IsCompact K) (hKU : K⊆U)
    (hF : ∀ θ,ContDiffOn ℝ 2 (F θ) U)
    (h₀ : Continuous (fun p : Θ × K => F p.1 p.2))
    (h₁ : Continuous (fun p : Θ × K => gradient (F p.1) p.2))
    (h₂ : Continuous (fun p : Θ × K => rawHessian (F p.1) p.2))
    (hpos : ∀ θ x,x∈K → 0<F θ x) :
    ∀ ε : ℝ,0<ε → ∃ β : ℝ,0<β ∧ ∀ θ,
      IntegrableOn (fun x => ‖rawHessian (F θ) x‖+energyWeight (F θ) x)
        (K∩{y : Ambient d | ‖gradient (F θ) y‖<β}) volume ∧
      (∫ x in K∩{y : Ambient d | ‖gradient (F θ) y‖<β},‖rawHessian (F θ) x‖+energyWeight (F θ) x)≤ε := by
  obtain ⟨a,M,H,ha,hM,hH,hLower,hGrad,hHess⟩ := compact_actual_C2_jets_bounds d F K hK h₀ h₁ h₂ hpos
  intro ε hε
  obtain ⟨β,hβ,hLoss⟩ := compact_local_C2_family_uniform_small_gradient_loss d F U K hU hK hKU hF h₀ h₁ h₂ hpos ε hε
  refine ⟨β,hβ,fun θ => ⟨?_,?_⟩⟩
  · exact smallGradientLoss_literal_integrableOn d (F θ) U K hK hKU (hF θ) a M H ha hM hH
      (hLower θ) (hGrad θ) (hHess θ) β
  · rw [←smallGradientLossIntegral_eq_literal_domain d (F θ) K β]
    exact hLoss θ

end HarmonicMeasure.Contact
