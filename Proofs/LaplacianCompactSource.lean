module

public import CompactSourceJetBounds
public import NewtonianSmoothCut
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section


/-! The literal Laplacian commutes with the actual smooth compact-source
integral. The Hessian trace is an explicit continuous linear functional,
so the result uses the checked second derivative formula and Bochner
integrability, including for atomic compactly carried sources. -/
noncomputable section
open Filter Set MeasureTheory InnerProductSpace
open scoped ContDiff Topology Laplacian
namespace HarmonicMeasure.Potential
open Annular
set_option maxSynthPendingDepth 10
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

def secondJetTrace (d : ℕ) :
    ((Euclidean d) →L[ℝ] ((Euclidean d) →L[ℝ] ℝ)) →L[ℝ] ℝ :=
  ∑ i : Fin d,(ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin d) ℝ i)).comp
    (ContinuousLinearMap.apply ℝ ((Euclidean d) →L[ℝ] ℝ) (EuclideanSpace.basisFun (Fin d) ℝ i))

theorem secondJetTrace_apply (d : ℕ)
    (T : (Euclidean d) →L[ℝ] ((Euclidean d) →L[ℝ] ℝ)) :
    secondJetTrace d T=∑ i : Fin d,T (EuclideanSpace.basisFun (Fin d) ℝ i)
      (EuclideanSpace.basisFun (Fin d) ℝ i) := by
  simp [secondJetTrace]

theorem laplacian_eq_secondJetTrace (d : ℕ) (f : Euclidean d → ℝ) (x : Euclidean d) :
    Δ f x=secondJetTrace d (fderiv ℝ (fderiv ℝ f) x) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp [secondJetTrace_apply,iteratedFDeriv_two_apply]

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]

theorem partialSecond_eq_slice (d : ℕ) (F : Euclidean d × Y → ℝ)
    (hF : ContDiff ℝ ∞ F) (x : Euclidean d) (y : Y) :
    HarmonicMeasure.firstPartial (HarmonicMeasure.firstPartial F) (x,y)=
      fderiv ℝ (fderiv ℝ (fun z => F (z,y))) x := by
  have h := compactSourcePotential_derivative_formulas F hF (Measure.dirac y) {y}
    isCompact_singleton (by simp)
  have he := congrFun h.2.1 x
  have hpot : compactSourcePotential (Measure.dirac y) F=(fun z => F (z,y)) := by
    funext z
    simp [compactSourcePotential]
  rw [hpot] at he
  simpa only [compactSourcePotential,integral_dirac] using he.symm

theorem laplacian_compactSourcePotential (d : ℕ) (F : Euclidean d × Y → ℝ)
    (hF : ContDiff ℝ ∞ F) (μ : Measure Y) [IsFiniteMeasure μ]
    (K : Set Y) (hK : IsCompact K) (hμ : μ Kᶜ=0) (x : Euclidean d) :
    Δ (compactSourcePotential μ F) x=∫ y,Δ (fun z => F (z,y)) x ∂μ := by
  have hF₂ := firstPartial_contDiff_infty (firstPartial_contDiff_infty hF)
  have hi : Integrable (fun y => HarmonicMeasure.firstPartial
      (HarmonicMeasure.firstPartial F) (x,y)) μ :=
    HarmonicMeasure.integrable_continuous_of_compact_carried μ K hK hμ
      (hF₂.continuous.comp (continuous_const.prodMk continuous_id))
  have he := congrFun (compactSourcePotential_derivative_formulas F hF μ K hK hμ).2.1 x
  rw [laplacian_eq_secondJetTrace,he]
  change secondJetTrace d (∫ y,HarmonicMeasure.firstPartial
      (HarmonicMeasure.firstPartial F) (x,y) ∂μ)=_
  rw [←(secondJetTrace d).integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with y
  rw [partialSecond_eq_slice d F hF x y,←laplacian_eq_secondJetTrace]

end HarmonicMeasure.Potential
