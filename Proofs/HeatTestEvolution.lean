module

public import CompactDerivIntegral
public import HeatReflectedTrace
public import CompactLaplacianTest
public import HeatBoundedDifferentiation

@[expose] public section


/-! Literal positive-time heat evolution of every actual smooth compact test.
Time differentiation uses a genuine finite compact volume carrier in an
exponential time chart. The spatial transfer uses the proved actual compact
Green identity. No heat equation of the convolution is supplied as a premise. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ContDiff Laplacian

namespace HarmonicMeasure.Heat

theorem realHeat_eq_restrict_tsupport (d : ℕ) (s : ℝ)
    (φ : Ambient d → ℝ) (x : Ambient d) :
    realHeat d s φ x = ∫ y in tsupport φ, kernel d s (x - y) * φ y := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]

theorem integral_reflected_trace_mul_test (d : ℕ) (t : ℝ)
    {φ : Ambient d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (x : Ambient d) :
    (∫ y, hessianTrace (fun z => kernel d t (x - z)) y * φ y) =
      realHeat d t (hessianTrace φ) x := by
  have hK : ContDiff ℝ (⊤ : ℕ∞) (fun z => kernel d t (x - z)) :=
    (kernel_contDiff d t).comp (contDiff_const.sub contDiff_id)
  have hi := HarmonicMeasure.Contact.compact_hessianTrace_self_adjoint d
    (fun z => kernel d t (x - z)) φ hK hφ hc
  calc
    _ = ∫ y, φ y * hessianTrace (fun z => kernel d t (x - z)) y := by
      apply integral_congr_ae
      exact ae_of_all _ fun _ => mul_comm _ _
    _ = _ := hi.2.2

theorem realHeat_test_hasDerivAt_time (d : ℕ)
    {φ : Ambient d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    {t : ℝ} (ht : 0 < t) (x : Ambient d) :
    HasDerivAt (fun s => realHeat d s φ x) (realHeat d t (hessianTrace φ) x) t := by
  let K := tsupport φ
  let μ : Measure (Ambient d) := volume.restrict K
  let _ : IsFiniteMeasure μ := ⟨by
    simpa only [μ, Measure.restrict_apply_univ] using hc.measure_lt_top⟩
  have hμ : μ Kᶜ = 0 := by
    change (volume.restrict (tsupport φ)) (tsupport φ)ᶜ = 0
    rw [Measure.restrict_apply (isClosed_tsupport φ).measurableSet.compl]
    simp only [compl_inter_self, measure_empty]
  let F : ℝ × Ambient d → ℝ := fun p => kernel d (Real.exp p.1) (x - p.2) * φ p.2
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    have hmap : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun q : ℝ × Ambient d => (Real.exp q.1, x - q.2)) p :=
      ((Real.contDiff_exp.comp contDiff_fst).prodMk (contDiff_const.sub contDiff_snd)).contDiffAt
    exact ((kernel_joint_contDiffAt d (Real.exp p.1, x - p.2) (Real.exp_pos _)).comp p hmap).mul
      (hφ.comp contDiff_snd).contDiffAt
  have he (r : ℝ) : (∫ y, F (r, y) ∂μ) = realHeat d (Real.exp r) φ x := by
    exact (realHeat_eq_restrict_tsupport d (Real.exp r) φ x).symm
  have hExp (r : ℝ) : HasDerivAt (fun s => realHeat d (Real.exp s) φ x)
      (Real.exp r * realHeat d (Real.exp r) (hessianTrace φ) x) r := by
    let D : Ambient d → ℝ := fun y => Real.exp r *
      (hessianTrace (fun z => kernel d (Real.exp r) (x - z)) y * φ y)
    have hD (y : Ambient d) : HasDerivAt (fun s => F (s, y)) (D y) r := by
      dsimp only [F, D]
      convert! ((kernel_time_derivative_reflected_trace d (Real.exp_pos r) x y).comp r
        (Real.hasDerivAt_exp r)).mul_const (φ y) using 1
      ring
    have hi := (hasDerivAt_integral_of_compact_carried μ K hc hμ (hF.of_le (by simp)) r D hD).2
    have hInt : (∫ y, D y ∂μ) = Real.exp r * realHeat d (Real.exp r) (hessianTrace φ) x := by
      dsimp only [D]
      rw [integral_const_mul]
      congr 1
      calc
        _ = ∫ y, hessianTrace (fun z => kernel d (Real.exp r) (x - z)) y * φ y := by
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro y hy
          rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
        _ = _ := integral_reflected_trace_mul_test d (Real.exp r) hφ hc x
    rw [hInt] at hi
    simpa only [he] using hi
  apply hasDerivAt_of_exp_chart ht
  simpa only [Real.exp_log ht] using hExp (Real.log t)

theorem realHeat_test_hasDerivAt_time_laplacian (d : ℕ)
    {φ : Ambient d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    {t : ℝ} (ht : 0 < t) (x : Ambient d) :
    HasDerivAt (fun s => realHeat d s φ x) (realHeat d t (fun y => Δ φ y) x) t := by
  have he : hessianTrace φ = fun y => Δ φ y :=
    funext (smooth_hessianTrace_eq_laplacian d hφ)
  rw [←he]
  exact realHeat_test_hasDerivAt_time d hφ hc ht x


end HarmonicMeasure.Heat
