module

public import AnnularHarmonicConstruction
public import AnnularHarmonicBound
public import PDEFoundation.Analysis.HilbertDictionary

@[expose] public section


/-! Exact native/Hilbert coordinate transport for the actual annular family.
The local C2 Laplacian dictionary adapts the attributed PDEF global proof to
pointwise C2 data. Probability pushforward and Bochner integrals are literal;
no norm identification or Harnack bound is postulated. -/
noncomputable section
open Filter Set MeasureTheory Metric InnerProductSpace PDE
open scoped ENNReal NNReal Topology ContDiff Laplacian
namespace HarmonicMeasure.Annular
open Potential
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10

theorem iteratedFDeriv_two_eq_dirDeriv2_at {d : ℕ} {f : Euclidean d → ℝ}
    {x : Euclidean d} (hf : ContDiffAt ℝ 2 f x) (v : Euclidean d) :
    iteratedFDeriv ℝ 2 f x ![v,v]=PDE.Internal.dirDeriv2 v f x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (by norm_num) : ContDiffAt ℝ 1 (fderiv ℝ f) x).differentiableAt (by norm_num)
  have he : fderiv ℝ (fun y => fderiv ℝ f y v) x=(fderiv ℝ (fderiv ℝ f) x).flip v := by
    have h := fderiv_clm_apply (𝕜 := ℝ) (c := fun y => fderiv ℝ f y) (u := fun _ => v)
      hfd (differentiableAt_const v)
    simpa using h
  rw [iteratedFDeriv_two_apply,PDE.Internal.dirDeriv2,he]
  simp [ContinuousLinearMap.flip_apply]

theorem native_laplacian_eq_hilbert_at {d : ℕ} (H : Euclidean d → ℝ) (x : Vec d)
    (hH : ContDiffAt ℝ 2 H (PDE.Internal.toHilbert x)) :
    euclideanCoordLaplacian (fun y => H (PDE.Internal.toHilbert y)) x=
      Δ H (PDE.Internal.toHilbert x) := by
  let v : Vec d → ℝ := fun y => H (PDE.Internal.toHilbert y)
  have he : v ∘ PDE.Internal.toHilbert.symm=H := by
    funext z
    simp only [Function.comp_def,v,ContinuousLinearEquiv.apply_symm_apply]
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis H (PDE.Internal.hilbertBasis d))
    (PDE.Internal.toHilbert x)]
  unfold euclideanCoordLaplacian
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDeriv_two_eq_dirDeriv2_at hH]
  change euclideanCoordSecondDeriv i i v x=PDE.Internal.dirDeriv2 (PDE.Internal.hilbertBasis d i) H (PDE.Internal.toHilbert x)
  rw [←he]
  exact (PDE.Internal.dirDeriv2_single_comp_toHilbert_symm v x i).symm

theorem normalized_hilbert_harmonic_uniform_upper {d : ℕ} (hd : 0<d)
    (H : Euclidean d → ℝ) (hH : ContDiffOn ℝ (⊤ : ℕ∞) H (ball 0 2))
    (hharm : ∀ z∈ball (0 : Euclidean d) 2,Δ H z=0)
    (hpos : ∀ z∈ball (0 : Euclidean d) 2,0≤H z)
    (μ : Measure (Euclidean d)) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ z ∂μ,z∈closedBall (0 : Euclidean d) (1/2))
    (I : ℝ) (hI : ∫ z,H z ∂μ=I) :
    ∀ y∈closedBall (0 : Euclidean d) (3/2),H y≤(28 : ℝ)^d*I := by
  let v : Vec d → ℝ := fun x => H (PDE.Internal.toHilbert x)
  let ν : Measure (Vec d) := μ.map (PDE.Internal.toHilbert.symm : Euclidean d → Vec d)
  have hBall : (PDE.Internal.toHilbert : Vec d → Euclidean d) ⁻¹' ball 0 2=euclideanBall 0 2 := by
    simpa only [map_zero] using PDE.Internal.preimage_ball_toHilbert (0 : Vec d) (by norm_num : (0 : ℝ)<2)
  have hMaps : MapsTo (PDE.Internal.toHilbert : Vec d → Euclidean d) (euclideanBall 0 2) (ball 0 2) := by
    intro x hx
    change x∈(PDE.Internal.toHilbert : Vec d → Euclidean d) ⁻¹' ball 0 2
    rwa [hBall]
  have hv : ContDiffOn ℝ (⊤ : ℕ∞) v (euclideanBall 0 2) :=
    hH.comp PDE.Internal.toHilbert.contDiff.contDiffOn hMaps
  have hh (x : Vec d) (hx : x∈euclideanBall (0 : Vec d) 2) : euclideanCoordLaplacian v x=0 := by
    rw [native_laplacian_eq_hilbert_at H x
      (((hH _ (hMaps hx)).contDiffAt (isOpen_ball.mem_nhds (hMaps hx))).of_le (by norm_num))]
    exact hharm _ (hMaps hx)
  have hp (x : Vec d) (hx : x∈euclideanBall (0 : Vec d) 2) : 0≤v x := hpos _ (hMaps hx)
  have hν : ∀ᵐ x ∂ν,x∈euclideanClosedBall (0 : Vec d) (1/2) := by
    apply (ae_map_iff PDE.Internal.toHilbert.symm.continuous.measurable.aemeasurable
      (isCompact_euclideanClosedBall (0 : Vec d) (by norm_num)).measurableSet).mpr
    filter_upwards [hμ] with z hz
    have he := PDE.Internal.preimage_closedBall_toHilbert (0 : Vec d) (by norm_num : (0 : ℝ)≤1/2)
    change PDE.Internal.toHilbert.symm z∈euclideanClosedBall (0 : Vec d) (1/2)
    rw [←he]
    change PDE.Internal.toHilbert (PDE.Internal.toHilbert.symm z)∈closedBall (PDE.Internal.toHilbert (0 : Vec d)) (1/2)
    simpa only [ContinuousLinearEquiv.apply_symm_apply,map_zero] using hz
  have hNI : ∫ x,v x ∂ν=I := by
    calc
      (∫ x,v x ∂ν)=(∫ z,v (PDE.Internal.toHilbert.symm z) ∂μ) :=
        PDE.Internal.toHilbert.symm.toHomeomorph.measurableEmbedding.integral_map v
      _=∫ z,H z ∂μ := by simp only [v,ContinuousLinearEquiv.apply_symm_apply]
      _=I := hI
  intro y hy
  have hNative : PDE.Internal.toHilbert.symm y∈euclideanClosedBall (0 : Vec d) (3/2) := by
    rw [←PDE.Internal.preimage_closedBall_toHilbert (0 : Vec d) (by norm_num : (0 : ℝ)≤3/2)]
    change PDE.Internal.toHilbert (PDE.Internal.toHilbert.symm y)∈closedBall (PDE.Internal.toHilbert (0 : Vec d)) (3/2)
    simpa only [ContinuousLinearEquiv.apply_symm_apply,map_zero] using hy
  have h := normalized_harmonic_uniform_upper hd v hv hh hp ν hν I hNI (PDE.Internal.toHilbert.symm y) hNative
  simpa only [v,ContinuousLinearEquiv.apply_symm_apply] using h

end HarmonicMeasure.Annular
