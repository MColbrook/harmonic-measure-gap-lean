module

public import HarmonicMeasure.MatrixEndpoint
public import HarmonicMeasure.CofactorBoundary
public import HarmonicMeasure.RadialWeights
public import HarmonicMeasure.EndpointIntegrability

@[expose] public section


/-!
Fixed-point matrix comparison in Proposition 5.1. The endpoint law is chosen
from the actual Hermitian tangent matrix before any weight is quantified.
The mixed cofactor contribution, derivative sign, product integrability,
signed averaging, and the literal zero-endpoint integration by parts are
all proved. This file does not identify a matrix with the contact geometry
of a heat-regularized potential or assert the geometric area formula.
-/

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped Topology BigOperators ComplexOrder

namespace HarmonicMeasure.Contact

def mixedJacobian {m : ℕ} (T : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → ℝ) (h₀ z : ℝ) : ℝ :=
  h₀*Matrix.det (1-z • T)+z*cofactorQuadratic (1-z • T) u

theorem mixedJacobian_continuous {m : ℕ} (T : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → ℝ) (h₀ : ℝ) : Continuous (mixedJacobian T u h₀) := by
  have hA : Continuous (fun z : ℝ => (1 : Matrix (Fin m) (Fin m) ℝ)-z • T) := by fun_prop
  have hAdj := hA.matrix_adjugate
  have hQ : Continuous (fun z : Real => cofactorQuadratic (1-z • T) u) := by
    unfold cofactorQuadratic
    change Continuous (fun z : Real => ∑ i : Fin m, u i * (∑ j : Fin m, (1-z • T).adjugate j i*u j))
    fun_prop
  exact (hA.matrix_det.const_mul h₀).add (continuous_id.mul hQ)

/-- The actual matrix endpoint law simultaneously compares every admissible
Lipschitz weight, with both sides genuine integrals and no sign restriction
on the scalar integrand. -/
theorem exists_matrix_scalar_comparison {m : ℕ} (hm : 1≤m)
    {T : Matrix (Fin m) (Fin m) ℝ} (hT : T.IsHermitian) (u : Fin m → ℝ)
    (h h₀ X : ℝ) (hh : h≤h₀) (hX : 0<X) (hX2 : X≤2)
    (htrace : T.trace = -h) (hEnd : (1-X • T).PosSemidef) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν (Ioc (0 : ℝ) X)ᶜ=0 ∧
      (∀ᵐ t ∂ν, Relaxation.EndpointAdmissible m h t) ∧
      ∀ G : ℝ → ℝ, Relaxation.IsWeight G → ∀ ε : ℝ, 0<ε →
        Integrable (fun t => Relaxation.endpoint m (Relaxation.cutoffWeight G ε) h t) ν ∧
        (∫ t, Relaxation.endpoint m (Relaxation.cutoffWeight G ε) h t ∂ν) ≤
          ∫ z in (0 : ℝ)..X, radialIntegrand (Matrix.det (1-z • T))
            (mixedJacobian T u h₀ z) (Relaxation.cutoffWeight G ε z)
              (deriv (Relaxation.cutoffWeight G ε) z) z := by
  obtain ⟨ν, hν, hs, had, htail, havg⟩ :=
    exists_matrix_endpoint_averaging hm hT h X hX hX2 htrace hEnd
  refine ⟨ν, hν, hs, had, ?_⟩
  intro G hG ε hε
  let L := Relaxation.cutoffWeight G ε
  let J : ℝ → ℝ := fun z => Matrix.det (1-z • T)
  let C : ℝ → ℝ := fun z => (1+h*z/(m : ℝ))^m
  let U : ℝ → ℝ := fun z => J z/C z
  let k : ℝ → ℝ := fun z => radialIntegrand (C z) (h*C z) (L z) (deriv L z) z
  let j : ℝ → ℝ := fun z => radialIntegrand (J z) (mixedJacobian T u h₀ z)
    (L z) (deriv L z) z
  have hInterior : ∀ z ∈ Ico (0 : ℝ) X, (1-z • T).PosDef :=
    shifted_posDef_before_endpoint hT X hX hEnd
  have hU : ∀ z ∈ Ioo (0 : ℝ) X, 0≤U z := by
    intro z hz
    exact (matrix_ratio_bounds hm hT h X hX htrace hInterior z ⟨hz.1.le, hz.2⟩).1.le
  have hXi : Relaxation.EndpointAdmissible m h X :=
    ⟨hX, hX2, semidefinite_endpoint_trace hT h X htrace hEnd⟩
  have hki : IntervalIntegrable k volume 0 X :=
    (axial_integral_identity_literal_cutoff hm hG hε h hXi).1
  have hkiOn : IntegrableOn k (Ioo (0 : ℝ) X) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hX.le).1 hki
  obtain ⟨hpInt, hUkInt⟩ := endpoint_law_integrability ν hν U X hX hs hU
    (fun z hz => htail z ⟨hz.1.le, hz.2⟩) k hkiOn
  have hAE : (fun t => ∫ z in (0 : ℝ)..t, k z) =ᵐ[ν]
      (fun t => Relaxation.endpoint m L h t) := by
    filter_upwards [had] with t ht
    exact (axial_integral_identity_literal_cutoff hm hG hε h ht).2
  have hRInt : Integrable (fun t => Relaxation.endpoint m L h t) ν := hpInt.congr hAE
  have hJ : Continuous J := by
    exact (show Continuous (fun z : ℝ => (1 : Matrix (Fin m) (Fin m) ℝ)-z • T) by fun_prop).matrix_det
  have hjInt : IntervalIntegrable j volume 0 X :=
    radialIntegrand_integrable_literal_cutoff J (mixedJacobian T u h₀) hJ
      (mixedJacobian_continuous T u h₀) hG hε hX hX2
  have hjOn : IntegrableOn j (Ioo (0 : ℝ) X) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hX.le).1 hjInt
  have hγ := cutoff_gamma_derivative_nonnegative hG hε hX hX2
  have hpoint : ∀ᵐ z ∂volume.restrict (Ioo (0 : ℝ) X), U z*k z≤j z := by
    filter_upwards [hγ, ae_restrict_mem measurableSet_Ioo] with z hγz hz
    have hpd := hInterior z ⟨hz.1.le, hz.2⟩
    have hM : h*J z≤mixedJacobian T u h₀ z :=
      mixed_hessian_term_lower hpd u h h₀ z hz.1.le hh
    have hb : 0<1+h*z/(m : ℝ) := comparison_factor_positive hm hT.eigenvalues h z
      (eigenvalue_trace hT htrace) ((shifted_posDef_iff hT z).mp hpd)
    have hC : C z≠0 := (pow_pos hb m).ne'
    have hmono := radialIntegrand_mono_in_M (J z) (mixedJacobian T u h₀ z)
      h (L z) (deriv L z) z hz.1 hM hγz
    change (J z/C z)*radialIntegrand (C z) (h*C z) (L z) (deriv L z) z≤_
    rw [← radialIntegrand_factor (J z) (C z) h (L z) (deriv L z) z hC]
    exact hmono
  have hbound : (∫ z in (0 : ℝ)..X, U z*k z)≤∫ z in (0 : ℝ)..X, j z := by
    rw [intervalIntegral.integral_of_le hX.le, intervalIntegral.integral_of_le hX.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_mono_ae hUkInt hjOn hpoint
  refine ⟨hRInt, ?_⟩
  calc
    (∫ t, Relaxation.endpoint m L h t ∂ν) = ∫ t, (∫ z in (0 : ℝ)..t, k z) ∂ν :=
      integral_congr_ae hAE.symm
    _ = ∫ z in (0 : ℝ)..X, U z*k z := havg k hkiOn
    _ ≤ ∫ z in (0 : ℝ)..X, j z := hbound


end HarmonicMeasure.Contact
