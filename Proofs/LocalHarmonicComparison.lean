module

public import AnnularNativeBridge
public import NewtonianTranslated

@[expose] public section


/-! Local Hilbert-space harmonic comparisons. The ball Harnack estimate is
an exact coordinate transport of the previously checked mean-value proof;
nonzero scalar changes of coordinates use Mathlib's iterated-jet equivalence. -/
noncomputable section
open Filter Set MeasureTheory Metric InnerProductSpace PDE
open scoped ENNReal NNReal Topology ContDiff Laplacian
namespace HarmonicMeasure.Annular
open Potential
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

theorem laplacian_homothety_at (d : ℕ) (f : Euclidean d → ℝ)
    (c : Euclidean d) (R : ℝ) (hR : R≠0) (y : Euclidean d) :
    Δ (fun z => f (c+R • z)) y=R^2*Δ f (c+R • y) := by
  let g : Euclidean d → ℝ := fun z => f (z+c)
  let L : Euclidean d ≃L[ℝ] Euclidean d :=
    ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := Euclidean d) (Units.mk0 R hR)
  have hL (z : Euclidean d) : L z=R • z := rfl
  have hD := L.iteratedFDerivWithin_comp_right g uniqueDiffOn_univ (Set.mem_univ (L y)) 2
  have hD' : iteratedFDeriv ℝ 2 (fun z : Euclidean d => g (R • z)) y=
      (iteratedFDeriv ℝ 2 g (L y)).compContinuousLinearMap (fun _ => L.toContinuousLinearMap) := by
    simpa only [Set.preimage_univ,iteratedFDerivWithin_univ,Function.comp_def,hL] using hD
  have he : (fun z : Euclidean d => f (c+R • z))=(fun z => g (R • z)) := by
    funext z
    simp only [g,add_comm]
  rw [he,congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis
    (fun z => g (R • z)) (EuclideanSpace.basisFun (Fin d) ℝ)) y,hD']
  have hEval (i : Fin d) :
      (iteratedFDeriv ℝ 2 g (L y)).compContinuousLinearMap (fun _ => L.toContinuousLinearMap)
        (fun _ => EuclideanSpace.basisFun (Fin d) ℝ i)=
      R^2*iteratedFDeriv ℝ 2 g (R • y) (fun _ => EuclideanSpace.basisFun (Fin d) ℝ i) := by
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousLinearEquiv.coe_coe,hL,ContinuousMultilinearMap.map_smul_univ,
      Finset.prod_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  have hLg : Δ g (R • y)=Δ f (c+R • y) := by
    dsimp only [g]
    rw [HarmonicMeasure.Potential.laplacian_translate,add_comm (R • y) c]
  rw [←hLg,congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis
    g (EuclideanSpace.basisFun (Fin d) ℝ)) (R • y),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hVec : ![EuclideanSpace.basisFun (Fin d) ℝ i,EuclideanSpace.basisFun (Fin d) ℝ i]=
      (fun _ : Fin 2 => EuclideanSpace.basisFun (Fin d) ℝ i) := by
    ext j
    fin_cases j <;> rfl
  simpa only [hVec] using hEval i


theorem nonnegative_hilbert_harmonic_harnack {d : ℕ} (hd : 0<d)
    (H : Euclidean d → ℝ) (hH : ContDiffOn ℝ (⊤ : ℕ∞) H (ball 0 2))
    (hharm : ∀ z∈ball (0 : Euclidean d) 2,Δ H z=0)
    (hpos : ∀ z∈ball (0 : Euclidean d) 2,0≤H z)
    (x y : Euclidean d) (hx : x∈closedBall (0 : Euclidean d) (1/2))
    (hy : y∈closedBall (0 : Euclidean d) (3/2)) : H y≤(28 : ℝ)^d*H x := by
  let v : Vec d → ℝ := fun z => H (PDE.Internal.toHilbert z)
  have hBall : (PDE.Internal.toHilbert : Vec d → Euclidean d) ⁻¹' ball 0 2=euclideanBall 0 2 := by
    simpa only [map_zero] using PDE.Internal.preimage_ball_toHilbert (0 : Vec d) (by norm_num : (0 : ℝ)<2)
  have hMaps : MapsTo (PDE.Internal.toHilbert : Vec d → Euclidean d) (euclideanBall 0 2) (ball 0 2) := by
    intro z hz
    change z∈(PDE.Internal.toHilbert : Vec d → Euclidean d) ⁻¹' ball 0 2
    rwa [hBall]
  have hv : ContDiffOn ℝ (⊤ : ℕ∞) v (euclideanBall 0 2) :=
    hH.comp PDE.Internal.toHilbert.contDiff.contDiffOn hMaps
  have hh (z : Vec d) (hz : z∈euclideanBall (0 : Vec d) 2) : euclideanCoordLaplacian v z=0 := by
    rw [native_laplacian_eq_hilbert_at H z
      (((hH _ (hMaps hz)).contDiffAt (isOpen_ball.mem_nhds (hMaps hz))).of_le (by norm_num))]
    exact hharm _ (hMaps hz)
  have hp (z : Vec d) (hz : z∈euclideanBall (0 : Vec d) 2) : 0≤v z := hpos _ (hMaps hz)
  have hxN : PDE.Internal.toHilbert.symm x∈euclideanClosedBall (0 : Vec d) (1/2) := by
    rw [←PDE.Internal.preimage_closedBall_toHilbert (0 : Vec d) (by norm_num : (0 : ℝ)≤1/2)]
    change PDE.Internal.toHilbert (PDE.Internal.toHilbert.symm x)∈closedBall (PDE.Internal.toHilbert (0 : Vec d)) (1/2)
    simpa only [ContinuousLinearEquiv.apply_symm_apply,map_zero] using hx
  have hyN : PDE.Internal.toHilbert.symm y∈euclideanClosedBall (0 : Vec d) (3/2) := by
    rw [←PDE.Internal.preimage_closedBall_toHilbert (0 : Vec d) (by norm_num : (0 : ℝ)≤3/2)]
    change PDE.Internal.toHilbert (PDE.Internal.toHilbert.symm y)∈closedBall (PDE.Internal.toHilbert (0 : Vec d)) (3/2)
    simpa only [ContinuousLinearEquiv.apply_symm_apply,map_zero] using hy
  have h := nonnegative_harmonic_harnack hd v hv hh hp
    (PDE.Internal.toHilbert.symm x) (PDE.Internal.toHilbert.symm y) hxN hyN
  simpa only [v,ContinuousLinearEquiv.apply_symm_apply] using h

end HarmonicMeasure.Annular
