module

public import TruncatedContactEndpoint
public import FullWeightControl

@[expose] public section


/-! Measurability of the actual matrix coefficients, full radial integrand
and shifted-center fields. The normal frame is the explicit measurable
reflection frame, so no measurable-selector axiom is assumed. -/
noncomputable section
open Set Filter MeasureTheory Matrix
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace BigOperators
namespace HarmonicMeasure.Contact

local instance (m : ℕ) : MeasurableSpace (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (MeasurableSpace (Fin m → Fin m → ℝ))
local instance (m : ℕ) : BorelSpace (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (BorelSpace (Fin m → Fin m → ℝ))

theorem rawHessian_apply_measurable (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (a : Ambient d → Ambient d) (ha : Measurable a) :
    Measurable (fun x => rawHessian v x (a x)) := by
  letI : MeasurableSpace (Ambient d →L[ℝ] Ambient d) := borel _
  letI : BorelSpace (Ambient d →L[ℝ] Ambient d) := ⟨rfl⟩
  have hH := (smooth_rawHessian_continuous d v hv).measurable
  have hEval : Continuous (fun p : (Ambient d →L[ℝ] Ambient d) × Ambient d => p.1 p.2) := by fun_prop
  exact hEval.measurable.comp (hH.prodMk ha)

theorem actualTangentMatrix_measurable (m : ℕ) (v : Ambient (m+1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0<v x) : Measurable (actualTangentMatrix m v) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  change Measurable (fun x => (energyWeight v x)⁻¹*
    inner ℝ (selectedNormalFrame m v x i.succ) (rawHessian v x (selectedNormalFrame m v x j.succ)))
  have hi := selectedNormalFrame_measurable m v hv i.succ
  have hj := rawHessian_apply_measurable (m+1) v hv _ (selectedNormalFrame_measurable m v hv j.succ)
  have hInner : Continuous (fun p : Ambient (m+1) × Ambient (m+1) => inner ℝ p.1 p.2) := by fun_prop
  exact (smooth_energyWeight_continuous (m+1) v hv hpos).measurable.inv.mul
    (hInner.measurable.comp (hi.prodMk hj))

theorem actualMixedVector_measurable (m : ℕ) (v : Ambient (m+1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0<v x) : Measurable (actualMixedVector m v) := by
  apply measurable_pi_lambda
  intro i
  change Measurable (fun x =>
    inner ℝ (selectedNormalFrame m v x i.succ) (rawHessian v x (normalMap (m+1) v x))/energyWeight v x)
  have hi := selectedNormalFrame_measurable m v hv i.succ
  have hj := rawHessian_apply_measurable (m+1) v hv _ (normalMap_measurable (m+1) v hv)
  have hInner : Continuous (fun p : Ambient (m+1) × Ambient (m+1) => inner ℝ p.1 p.2) := by fun_prop
  exact (hInner.measurable.comp (hi.prodMk hj)).div
    (smooth_energyWeight_continuous (m+1) v hv hpos).measurable

theorem normalizedNormalCurvature_measurable (m : ℕ) (v : Ambient (m+1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0<v x) : Measurable (normalizedNormalCurvature m v) := by
  change Measurable (fun x => normalSecond (rawHessian v x) (gradient v x)/energyWeight v x)
  exact (smooth_normalSecond_measurable (m+1) v hv).div
    (smooth_energyWeight_continuous (m+1) v hv hpos).measurable

theorem cofactorQuadratic_joint_continuous (m : ℕ) :
    Continuous (fun p : Matrix (Fin m) (Fin m) ℝ × (Fin m → ℝ) => cofactorQuadratic p.1 p.2) := by
  have hAdj : Continuous (fun p : Matrix (Fin m) (Fin m) ℝ × (Fin m → ℝ) => p.1.adjugate) := continuous_fst.matrix_adjugate
  unfold cofactorQuadratic
  change Continuous (fun p : Matrix (Fin m) (Fin m) ℝ × (Fin m → ℝ) =>
    ∑ i, p.2 i*(∑ j, p.1.adjugate j i*p.2 j))
  fun_prop

theorem actualRadialJ_measurable (m : ℕ) (v : Ambient (m+1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0<v x) :
    Measurable (fun p : ℝ × Ambient (m+1) => actualRadialJ m v p.2 p.1) := by
  have hT : Measurable (fun p : ℝ × Ambient (m+1) => actualTangentMatrix m v p.2) := (actualTangentMatrix_measurable m v hv hpos).comp measurable_snd
  have hA : Measurable (fun p : ℝ × Ambient (m+1) => (1 : Matrix (Fin m) (Fin m) ℝ)-p.1 • actualTangentMatrix m v p.2) :=
    by
      apply Measurable.of_eval
      intro i
      apply Measurable.of_eval
      intro j
      change Measurable (fun p : ℝ × Ambient (m+1) => (1 : Matrix (Fin m) (Fin m) ℝ) i j-p.1*actualTangentMatrix m v p.2 i j)
      exact measurable_const.sub (measurable_fst.mul ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hT)))
  have hd : Continuous (Matrix.det : Matrix (Fin m) (Fin m) ℝ → ℝ) := continuous_id.matrix_det
  exact hd.measurable.comp hA

theorem actualRadialM_measurable (m : ℕ) (v : Ambient (m+1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0<v x) :
    Measurable (fun p : ℝ × Ambient (m+1) => actualRadialM m v p.2 p.1) := by
  have hT : Measurable (fun p : ℝ × Ambient (m+1) => actualTangentMatrix m v p.2) := (actualTangentMatrix_measurable m v hv hpos).comp measurable_snd
  have hu : Measurable (fun p : ℝ × Ambient (m+1) => actualMixedVector m v p.2) := (actualMixedVector_measurable m v hv hpos).comp measurable_snd
  have hh : Measurable (fun p : ℝ × Ambient (m+1) => normalizedNormalCurvature m v p.2) := (normalizedNormalCurvature_measurable m v hv hpos).comp measurable_snd
  have hA : Measurable (fun p : ℝ × Ambient (m+1) => (1 : Matrix (Fin m) (Fin m) ℝ)-p.1 • actualTangentMatrix m v p.2) :=
    by
      apply Measurable.of_eval
      intro i
      apply Measurable.of_eval
      intro j
      change Measurable (fun p : ℝ × Ambient (m+1) => (1 : Matrix (Fin m) (Fin m) ℝ) i j-p.1*actualTangentMatrix m v p.2 i j)
      exact measurable_const.sub (measurable_fst.mul ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hT)))
  have hC := (cofactorQuadratic_joint_continuous m).measurable.comp (hA.prodMk hu)
  exact (hh.mul (actualRadialJ_measurable m v hv hpos)).add (measurable_fst.mul hC)

theorem actualRadialIntegrand_measurable (m : ℕ) (v : Ambient (m+1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0<v x)
    {G : ℝ → ℝ} (hG : Relaxation.IsWeight G) {ε : ℝ} (hε : 0<ε) :
    Measurable (fun p : ℝ × Ambient (m+1) => actualRadialIntegrand m v G ε p.2 p.1) := by
  obtain ⟨K,hK,_,_⟩ := fullCutoffWeight_global_control hG hε
  have hJ := actualRadialJ_measurable m v hv hpos
  have hM := actualRadialM_measurable m v hv hpos
  have hL : Measurable (fun p : ℝ × Ambient (m+1) => fullCutoffWeight G ε p.1) := hK.continuous.measurable.comp measurable_fst
  have hD : Measurable (fun p : ℝ × Ambient (m+1) => deriv (fullCutoffWeight G ε) p.1) := (measurable_deriv (fullCutoffWeight G ε)).comp measurable_fst
  unfold actualRadialIntegrand radialIntegrand
  fun_prop

theorem radialScale_measurable (m : ℕ) (v : Ambient (m+1) → ℝ) (hv : ContDiff ℝ ∞ v) :
    Measurable (radialScale m v) :=
  (smooth_gradient (m+1) v hv).continuous.measurable.norm.div hv.continuous.measurable

theorem normalizedContactEndpoint_measurable (m : ℕ) (v : Ambient (m+1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0<v x) : Measurable (normalizedContactEndpoint m v) := by
  have hp := (physicalContactEndpoint_measurable (m+1) v hv).prodMk measurable_id
  have hZ := (normalizedRadius_joint_measurable m v hv hpos).comp hp
  exact (measurable_const : Measurable (fun _ : Ambient (m+1) => (2 : ℝ))).min hZ

theorem centeredRadialIntegrand_measurable (m : ℕ) (v ψ : Ambient (m+1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0<v x) (hψ : Continuous ψ)
    {G : ℝ → ℝ} (hG : Relaxation.IsWeight G) {ε : ℝ} (hε : 0<ε) :
    Measurable (fun p : ℝ × Ambient (m+1) => centeredRadialIntegrand m v ψ G ε p.2 p.1) := by
  have hs : Measurable (fun p : ℝ × Ambient (m+1) => radialScale m v p.2) := (radialScale_measurable m v hv).comp measurable_snd
  have hn : Measurable (fun p : ℝ × Ambient (m+1) => normalMap (m+1) v p.2) := (normalMap_measurable (m+1) v hv).comp measurable_snd
  have hCenter : Measurable (fun p : ℝ × Ambient (m+1) => contactMap (m+1) v (p.1/radialScale m v p.2) p.2) := by
    unfold contactMap
    exact measurable_snd.sub ((measurable_fst.div hs).smul hn)
  exact (hψ.measurable.comp hCenter).mul (actualRadialIntegrand_measurable m v hv hpos hG hε)

end HarmonicMeasure.Contact
