module

public import HarmonicJetBounds
public import JetDerivativeMaps

@[expose] public section


/-! Actual third Frechet derivatives of a harmonic function are controlled
by the already proved coordinate-jet derivative bounds. This reuses the
attributed harmonic interior estimates; no new harmonic bound is assumed. -/
noncomputable section
open Filter Set PDE
open scoped Topology ContDiff
namespace HarmonicMeasure.Annular
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

theorem native_third_derivative_eq_coordinateJet {d : ℕ} (v : Vec d → ℝ)
    (U : Set (Vec d)) (hU : IsOpen U) (hv : ContDiffOn ℝ (⊤ : ℕ∞) v U)
    (x : Vec d) (hx : x∈U) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x=
      (jetSecondDerivative d).comp (fderiv ℝ (coordinateSecondJet v) x) := by
  have hdJ : DifferentiableAt ℝ (coordinateSecondJet v) x :=
    (((coordinateSecondJet_contDiffOn v U hU hv) x hx).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp)
  have he : fderiv ℝ (fderiv ℝ v)=ᶠ[𝓝 x] fun y => jetSecondDerivative d (coordinateSecondJet v y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact second_derivative_eq_coordinate_jet v y
      (((hv y hy).contDiffAt (hU.mem_nhds hy)).of_le (by norm_num))
  exact he.fderiv_eq.trans (((jetSecondDerivative d).hasFDerivAt.comp x hdJ.hasFDerivAt).fderiv)

theorem native_harmonic_uniform_nested_C3_bound (d : ℕ) (hd : 0<d)
    (M : ℝ) (hM : 0≤M) : ∃ C : ℝ,0<C ∧ ∀ v : Vec d → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) v (euclideanBall 0 2) →
      (∀ z∈euclideanBall (0 : Vec d) 2,euclideanCoordLaplacian v z=0) →
      (∀ z∈euclideanClosedBall (0 : Vec d) (3/2),|v z|≤M) →
      ∀ x∈euclideanClosedBall (0 : Vec d) (11/8),
        ‖v x‖≤C ∧ ‖fderiv ℝ v x‖≤C ∧ ‖fderiv ℝ (fderiv ℝ v) x‖≤C ∧
          ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x‖≤C := by
  let H : ℝ := harmonicCoordinateJetBound d M
  let A₁ : ℝ := ‖jetFirstDerivative d‖*H
  let A₂ : ℝ := ‖jetSecondDerivative d‖*H
  let A₃ : ℝ := ‖jetSecondDerivative d‖*((d : ℝ)*H)
  let C : ℝ := 1+|M|+|A₁|+|A₂|+|A₃|
  have hMC : M≤C := by dsimp only [C];linarith [le_abs_self M,abs_nonneg A₁,abs_nonneg A₂,abs_nonneg A₃]
  have h₁C : A₁≤C := by dsimp only [C];linarith [le_abs_self A₁,abs_nonneg M,abs_nonneg A₂,abs_nonneg A₃]
  have h₂C : A₂≤C := by dsimp only [C];linarith [le_abs_self A₂,abs_nonneg M,abs_nonneg A₁,abs_nonneg A₃]
  have h₃C : A₃≤C := by dsimp only [C];linarith [le_abs_self A₃,abs_nonneg M,abs_nonneg A₁,abs_nonneg A₂]
  refine ⟨C,by dsimp only [C];positivity,?_⟩
  intro v hv hharm hvM x hx
  have hx2 : x∈euclideanBall (0 : Vec d) 2 :=
    euclideanClosedBall_subset_euclideanBall (by norm_num) (by norm_num) hx
  have hxM : x∈euclideanClosedBall (0 : Vec d) (3/2) :=
    euclideanBall_subset_euclideanClosedBall _ _
      (euclideanClosedBall_subset_euclideanBall (by norm_num) (by norm_num) hx)
  have hJet := harmonic_secondJet_norm_le hd v hv hharm M hM hvM x hx
  have hDJet := harmonic_secondJet_fderiv_norm_le hd v hv hharm M hM hvM x hx
  refine ⟨?_,?_,?_,?_⟩
  · have hval : ‖v x‖≤M := by simpa only [Real.norm_eq_abs] using hvM x hxM
    exact hval.trans hMC
  · rw [first_derivative_eq_coordinate_jet]
    exact ((jetFirstDerivative d).le_opNorm_of_le hJet).trans h₁C
  · rw [second_derivative_eq_coordinate_jet v x
      (((hv x hx2).contDiffAt ((isOpen_euclideanBall _ _).mem_nhds hx2)).of_le (by norm_num))]
    exact ((jetSecondDerivative d).le_opNorm_of_le hJet).trans h₂C
  · rw [native_third_derivative_eq_coordinateJet v _ (isOpen_euclideanBall _ _) hv x hx2]
    exact ((jetSecondDerivative d).opNorm_comp_le _).trans
      ((mul_le_mul_of_nonneg_left hDJet (norm_nonneg _)).trans h₃C)

end HarmonicMeasure.Annular
