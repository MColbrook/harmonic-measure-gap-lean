module

public import AnnularPotentialCancellation
public import NewtonianOffSourceHarmonic

@[expose] public section


/-! Actual homothety words and Laplacian transport. The homothety form of
each defining map is the manuscript's geometric input; it is not inferred
from a general metric dilation. The word formula and derivative transport
are proved from that genuine form. -/
noncomputable section
open Filter Set MeasureTheory InnerProductSpace
open HarmonicMeasure.SelfSimilar
open scoped ENNReal NNReal Topology ContDiff Laplacian
namespace HarmonicMeasure.Annular
open Potential
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10

variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]

theorem wordMap_homothety (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (w : List I) (y : Euclidean d) :
    S.wordMap w y=S.wordMap w 0+(S.wordRatio w : ℝ) • y := by
  induction w generalizing y with
  | nil => simp [SimilaritySystem.wordMap,SimilaritySystem.wordRatio]
  | cons i w ih =>
    change S.wordMap w (S.maps i y)=S.wordMap w (S.maps i 0)+(S.wordRatio (i::w) : ℝ) • y
    rw [ih (S.maps i y),ih (S.maps i 0),hHom i y]
    simp [SimilaritySystem.wordRatio,smul_add,smul_smul,mul_comm,add_assoc]

def homothetyHomeomorph (d : ℕ) (c : Euclidean d) (R : ℝ) (hR : R≠0) :
    Euclidean d ≃ₜ Euclidean d where
  toFun x := c+R • x
  invFun x := R⁻¹ • (x-c)
  left_inv x := by simp [smul_smul,inv_mul_cancel₀ hR]
  right_inv x := by simp [smul_smul,mul_inv_cancel₀ hR]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem laplacian_homothety_global (d : ℕ) (f : Euclidean d → ℝ)
    (hf : ContDiff ℝ 2 f) (c : Euclidean d) (R : ℝ) (y : Euclidean d) :
    Δ (fun x => f (c+R • x)) y=R^2*Δ f (c+R • y) := by
  let g : Euclidean d → ℝ := fun z => f (z+c)
  have hg : ContDiff ℝ 2 g := hf.comp (contDiff_id.add contDiff_const)
  have he : (fun x => f (c+R • x))=(fun x => g (R • x)) := by
    funext x
    simp only [g,add_comm]
  rw [he]
  have hD := congrFun (iteratedFDeriv_comp_const_smul R hg) y
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis
    (fun x => g (R • x)) (EuclideanSpace.basisFun (Fin d) ℝ)) y,hD]
  simp only [ContinuousMultilinearMap.smul_apply,smul_eq_mul,←Finset.mul_sum]
  rw [←congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis g (EuclideanSpace.basisFun (Fin d) ℝ)) (R • y)]
  dsimp only [g]
  rw [laplacian_translate,add_comm (R • y) c]

theorem newtonianPotential_homothety_harmonic (d : ℕ) (hd : 3≤d)
    (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    (K : Set (Euclidean d)) (hK : IsCompact K) (hμ : μ Kᶜ=0)
    (c : Euclidean d) (R : ℝ) (y : Euclidean d) (hy : c+R • y∉K) :
    Δ (fun x => (newtonianPotential d μ (c+R • x)).toReal) y=0 := by
  obtain ⟨δ,hδ,ε,hε,he⟩ := newtonianPotential_local_cut d hd μ K hK hμ (c+R • y) hy
  have hP : (fun z => (newtonianPotential d μ z).toReal)=ᶠ[𝓝 (c+R • y)] cutNewtonianPotential d δ μ := by
    filter_upwards [Metric.ball_mem_nhds (c+R • y) hε] with z hz
    exact (he z hz).2
  have hAff : Continuous (fun x : Euclidean d => c+R • x) :=
    by fun_prop
  have hComp := hP.comp_tendsto (hAff.continuousAt (x := y))
  dsimp only [Function.comp_def] at hComp
  rw [laplacian_eq_secondJetTrace,(hComp.fderiv (𝕜 := ℝ)).fderiv_eq,←laplacian_eq_secondJetTrace]
  rw [laplacian_homothety_global d _ ((cutNewtonianPotential_contDiff d hδ μ K hK hμ).of_le (by norm_num))]
  have hZero : Δ (cutNewtonianPotential d δ μ) (c+R • y)=0 := by
    rw [laplacian_eq_secondJetTrace,←(hP.fderiv (𝕜 := ℝ)).fderiv_eq,←laplacian_eq_secondJetTrace]
    exact newtonianPotential_harmonic_off_source d hd μ K hK hμ _ hy
  rw [hZero,mul_zero]

end HarmonicMeasure.Annular
