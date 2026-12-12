module

public import HarmonicMeasure.MatrixComparison
public import HarmonicMeasure.EndpointAveraging

@[expose] public section


noncomputable section
open Set Matrix MeasureTheory
open scoped BigOperators Topology ComplexOrder

namespace HarmonicMeasure.Contact

/-- Positive semidefiniteness at a positive endpoint implies strict positivity
at every preceding nonnegative radius, including zero. -/
theorem shifted_posDef_before_endpoint {m : ℕ} {T : Matrix (Fin m) (Fin m) ℝ}
    (hT : T.IsHermitian) (X : ℝ) (hX : 0<X) (hEnd : (1-X • T).PosSemidef)
    (z : ℝ) (hz : z ∈ Ico (0 : ℝ) X) : (1-z • T).PosDef := by
  apply (shifted_posDef_iff hT z).mpr
  intro i
  have hend := (shifted_posSemidef_iff hT X).mp hEnd i
  by_cases hi : 0<hT.eigenvalues i
  · have hh := mul_pos (sub_pos.mpr hz.2) hi
    nlinarith
  · have hn := mul_nonpos_of_nonneg_of_nonpos hz.1 (le_of_not_gt hi)
    linarith

theorem shifted_posSemidef_to_endpoint {m : ℕ} {T : Matrix (Fin m) (Fin m) ℝ}
    (hT : T.IsHermitian) (X : ℝ) (hX : 0<X) (hEnd : (1-X • T).PosSemidef)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) X) : (1-t • T).PosSemidef := by
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · exact (shifted_posDef_before_endpoint hT X hX hEnd t ⟨ht.1, hlt⟩).posSemidef
  · exact hEnd

/-- The source's random endpoint and signed averaging identity for an actual
contact matrix. Only endpoint matrix semidefiniteness and its exact trace are
inputs; the interior comparison and probability law are derived. -/
theorem exists_matrix_endpoint_averaging {m : ℕ} (hm : 1≤m)
    {T : Matrix (Fin m) (Fin m) ℝ} (hT : T.IsHermitian) (h X : ℝ)
    (hX : 0<X) (hX2 : X≤2) (ht : T.trace = -h) (hEnd : (1-X • T).PosSemidef) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν (Ioc (0 : ℝ) X)ᶜ=0 ∧
      (∀ᵐ t ∂ν, 0<t ∧ t≤2 ∧ -(m : ℝ)≤h*t) ∧
      (∀ z ∈ Ico (0 : ℝ) X,
        ν (Ioi z)=ENNReal.ofReal (Matrix.det (1-z • T)/(1+h*z/(m : ℝ))^m)) ∧
      ∀ k : ℝ → ℝ, IntegrableOn k (Ioo (0 : ℝ) X) →
        (∫ t, (∫ z in (0 : ℝ)..t, k z) ∂ν) =
          ∫ z in (0 : ℝ)..X, (Matrix.det (1-z • T)/(1+h*z/(m : ℝ))^m)*k z := by
  have hc : ∀ z ∈ Ico (0 : ℝ) X, (1-z • T).PosDef :=
    shifted_posDef_before_endpoint hT X hX hEnd
  have hf : ∀ z ∈ Ico (0 : ℝ) X, ∀ i, 0<1-z*hT.eigenvalues i :=
    fun z hz => (shifted_posDef_iff hT z).mp (hc z hz)
  have htrace := eigenvalue_trace hT ht
  obtain ⟨ν, hν, hs, htail⟩ := exists_jacobian_endpoint_law hm hT.eigenvalues h X hX htrace hf
  refine ⟨ν, hν, hs, ?_, ?_, ?_⟩
  · have hae : ∀ᵐ t ∂ν, t ∈ Ioc (0 : ℝ) X := by rw [ae_iff]; exact hs
    filter_upwards [hae] with t htmem
    exact ⟨htmem.1, htmem.2.trans hX2,
      semidefinite_endpoint_trace hT h t ht
        (shifted_posSemidef_to_endpoint hT X hX hEnd t ⟨htmem.1.le, htmem.2⟩)⟩
  · intro z hz
    simpa only [shifted_det_eq_product hT, jacobianRatio] using htail z hz
  · intro k hk
    have hnonneg : ∀ z ∈ Ioo (0 : ℝ) X, 0≤jacobianRatio hT.eigenvalues h z := by
      intro z hz
      exact (jacobianRatio_bounds hm hT.eigenvalues h X hX htrace hf z ⟨hz.1.le, hz.2⟩).1.le
    have heq := endpoint_law_averaging ν hν (jacobianRatio hT.eigenvalues h) X hX hs
      hnonneg (fun z hz => htail z ⟨hz.1.le, hz.2⟩) k hk
    simpa only [shifted_det_eq_product hT, jacobianRatio] using heq


end HarmonicMeasure.Contact
