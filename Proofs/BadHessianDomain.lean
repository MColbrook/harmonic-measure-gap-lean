module

public import UniformBadHessian

@[expose] public section


/-! Literal-domain versions of the actual C W < |H| loss. Every Bochner
integral has proved integrability; indicator/default-integral shortcuts
are not used as substitutes for the source estimate. -/
noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace
namespace HarmonicMeasure.Contact

theorem measurableSet_badHessian (d : ℕ) (v : Ambient d → ℝ) (hv : Measurable v) (C : ℝ) :
    MeasurableSet {y : Ambient d | C*energyWeight v y<‖rawHessian v y‖} := by
  have hg := arbitrary_gradient_measurable d v
  have hN : Measurable (fun x => ‖gradient v x‖^2) := by fun_prop
  exact measurableSet_lt (measurable_const.mul (hN.div hv))
    (arbitrary_rawHessian_norm_measurable d v)

theorem badHessianLossIntegral_eq_literal_domain (d : ℕ) (v : Ambient d → ℝ)
    (hv : Measurable v) (K : Set (Ambient d)) (C : ℝ) :
    (∫ x in K,badHessianLoss d v C x)=
      ∫ x in K∩{y : Ambient d | C*energyWeight v y<‖rawHessian v y‖},energyWeight v x+‖rawHessian v x‖ := by
  unfold badHessianLoss
  rw [integral_indicator (measurableSet_badHessian d v hv C),
    Measure.restrict_restrict (measurableSet_badHessian d v hv C),inter_comm]

theorem badHessianLoss_literal_integrableOn (d : ℕ) (v : Ambient d → ℝ)
    (hv : Measurable v) (K : Set (Ambient d)) (C : ℝ)
    (hi : IntegrableOn (badHessianLoss d v C) K) :
    IntegrableOn (fun x => energyWeight v x+‖rawHessian v x‖)
      (K∩{y : Ambient d | C*energyWeight v y<‖rawHessian v y‖}) := by
  change Integrable ({y | C*energyWeight v y<‖rawHessian v y‖}.indicator
    (fun x => energyWeight v x+‖rawHessian v x‖)) (volume.restrict K) at hi
  rw [integrable_indicator_iff (measurableSet_badHessian d v hv C)] at hi
  change Integrable (fun x => energyWeight v x+‖rawHessian v x‖)
    ((volume.restrict K).restrict {y | C*energyWeight v y<‖rawHessian v y‖}) at hi
  rw [Measure.restrict_restrict (measurableSet_badHessian d v hv C),inter_comm] at hi
  exact hi

theorem uniform_badHessian_literal_of_uniform_C3 (d : ℕ) {ι : Type*}
    (f : ι → Ambient d → ℝ) (U K : Set (Ambient d))
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K⊆U)
    (hf : ∀ i,ContDiffOn ℝ 3 (f i) U) (hMeas : ∀ i,Measurable (f i))
    (hpos : ∀ i x,x∈K → 0<f i x) (B : ℝ) (hB : 0≤B)
    (hBound : ∀ i x,x∈U → ∀ n : ℕ,n≤3 → ‖iteratedFDeriv ℝ n (f i) x‖≤B) :
    ∀ ε : ℝ,0<ε → ∃ C : ℝ,1≤C ∧ ∀ i,
      IntegrableOn (fun x => energyWeight (f i) x+‖rawHessian (f i) x‖)
        (K∩{y : Ambient d | C*energyWeight (f i) y<‖rawHessian (f i) y‖}) ∧
      (∫ x in K∩{y : Ambient d | C*energyWeight (f i) y<‖rawHessian (f i) y‖},
        energyWeight (f i) x+‖rawHessian (f i) x‖)≤ε := by
  intro ε hε
  obtain ⟨C,hC,hAll⟩ := uniform_badHessianLoss_of_uniform_C3 d f U K hU hK hKU hf hMeas hpos B hB hBound ε hε
  refine ⟨C,hC,fun i => ⟨badHessianLoss_literal_integrableOn d (f i) (hMeas i) K C (hAll i).1,?_⟩⟩
  rw [←badHessianLossIntegral_eq_literal_domain d (f i) (hMeas i) K C]
  exact (hAll i).2

end HarmonicMeasure.Contact
