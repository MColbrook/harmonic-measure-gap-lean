module

public import UniformCriticalHessian
public import BadHessianLoss

@[expose] public section


/-! True uniform Hessian/energy loss on C W < |H| for an actual local C3
family. Only individual function positivity is used. No positivity of
C2 limit functions, uniform lower bound, or desired loss premise is assumed. -/
noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace
namespace HarmonicMeasure.Contact
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

theorem uniform_badHessianLoss_of_uniform_C3 (d : ℕ) {ι : Type*}
    (f : ι → Ambient d → ℝ) (U K : Set (Ambient d))
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K⊆U)
    (hf : ∀ i,ContDiffOn ℝ 3 (f i) U) (hMeas : ∀ i,Measurable (f i))
    (hpos : ∀ i x,x∈K → 0<f i x) (B : ℝ) (hB : 0≤B)
    (hBound : ∀ i x,x∈U → ∀ n : ℕ,n≤3 → ‖iteratedFDeriv ℝ n (f i) x‖≤B) :
    ∀ ε : ℝ,0<ε → ∃ C : ℝ,1≤C ∧ ∀ i,
      IntegrableOn (badHessianLoss d (f i) C) K ∧
        (∫ x in K,badHessianLoss d (f i) C x)≤ε := by
  intro ε hε
  obtain ⟨β,hβ,hLoss⟩ := uniform_smallGradientHessian_of_uniform_C3 d f U K hU hK hKU hf B hB hBound
    (ε/2) (half_pos hε)
  let C : ℝ := 1+(B+1)^2/β^2
  have hC : 1≤C := by
    have hq : 0≤(B+1)^2/β^2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
    dsimp only [C]
    linarith
  have hCB : B^2<C*β^2 := by
    have hb : β^2≠0 := ne_of_gt (sq_pos_of_pos hβ)
    have he : C*β^2=β^2+(B+1)^2 := by
      dsimp only [C]
      field_simp <;> ring
    rw [he]
    nlinarith [sq_pos_of_pos hβ]
  let μ : Measure (Ambient d) := volume.restrict K
  have hμ : IsFiniteMeasure μ := ⟨by simpa only [μ,Measure.restrict_apply_univ] using hK.measure_lt_top⟩
  letI := hμ
  refine ⟨C,hC,?_⟩
  intro i
  have hHB (x : Ambient d) (hx : x∈K) : ‖rawHessian (f i) x‖≤B := by
    rw [rawHessian_norm_eq_nested d _ x (((hf i x (hKU hx)).contDiffAt
      (hU.mem_nhds (hKU hx))).of_le (by norm_num))]
    exact (HarmonicMeasure.Annular.nested_derivative_norms_le_of_iterated _ x B
      (hBound i x (hKU hx))).2.2.1
  have hF0 (x : Ambient d) (hx : x∈K) : f i x≤B :=
    (Real.le_norm_self _).trans (by simpa only [norm_iteratedFDeriv_zero] using hBound i x (hKU hx) 0 (by norm_num))
  have hPoint (x : Ambient d) (hx : x∈K) :
      badHessianLoss d (f i) C x≤2*smallGradientHessianLoss d (f i) β x :=
    badHessianLoss_le_smallGradientHessian d (f i) C B β hC hB hβ hCB x
      (hpos i x hx) (hF0 x hx) (hHB x hx)
  have hi : Integrable (smallGradientHessianLoss d (f i) β) μ := by
    apply (integrable_const B).mono' (smallGradientHessian_measurable d (f i) β).aestronglyMeasurable
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (smallGradientHessian_nonnegative d (f i) β x)]
    exact (smallGradientHessian_le_norm d (f i) β x).trans (hHB x hx)
  have hiBad : Integrable (badHessianLoss d (f i) C) μ := by
    apply (hi.const_mul 2).mono' (badHessianLoss_measurable d (f i) (hMeas i) C).aestronglyMeasurable
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (badHessianLoss_nonnegative d (f i) C x (hpos i x hx))]
    exact hPoint x hx
  refine ⟨hiBad,?_⟩
  calc
    (∫ x in K,badHessianLoss d (f i) C x)≤∫ x in K,2*smallGradientHessianLoss d (f i) β x :=
      integral_mono_ae hiBad (hi.const_mul 2) (by
        filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
        exact hPoint x hx)
    _=2*smallGradientHessianIntegral d (f i) K β := by rw [integral_const_mul];rfl
    _≤2*(ε/2) := mul_le_mul_of_nonneg_left (hLoss i) (by norm_num)
    _=ε := by ring

end HarmonicMeasure.Contact
