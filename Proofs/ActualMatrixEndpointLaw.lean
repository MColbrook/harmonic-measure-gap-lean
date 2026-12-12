module

public import ActualLiteralRadialBudget
public import HarmonicMeasure.MatrixScalarTail
public import HarmonicMeasure.CutoffMinorantComparison

@[expose] public section


/-! The scalar law and quantitative minorant inequality for the actual
Hessian/contact endpoint, without a geometric PSD or trace hypothesis.
Those matrix properties and the endpoint are derived from actual contacts.
The one actual law is chosen before all admissible weights and cutoffs. -/
noncomputable section
open Set Filter MeasureTheory Matrix
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace BigOperators ComplexOrder
namespace HarmonicMeasure.Contact

theorem actual_curvature_le_normalizedNormalCurvature (m : ℕ) (v : Ambient (m+1) → ℝ)
    (x : Ambient (m+1)) (hpos : 0<v x) (hg : gradient v x≠0) (htrace : 0≤hessianTrace v x) :
    curvature v x≤normalizedNormalCurvature m v x := by
  rw [curvature,pointCurvature,if_pos (norm_pos_iff.mpr hg)]
  exact div_le_div_of_nonneg_right (sub_le_self _ htrace)
    (pointWeight_nonnegative _ _ hpos)

theorem exists_actual_contact_endpoint_law (m : ℕ) (hm : 1≤m)
    (v : Ambient (m+1) → ℝ) (hv : ContDiff ℝ ∞ v) (hpos : ∀ x,0<v x)
    (htrace : ∀ x,0<hessianTrace v x) (x : Ambient (m+1)) (hg : gradient v x≠0) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      ν (Ioc (0 : ℝ) (normalizedContactEndpoint m v x))ᶜ=0 ∧
      (∀ᵐ t ∂ν,Relaxation.EndpointAdmissible m (curvature v x) t) ∧
      (∀ z∈Ico (0 : ℝ) (normalizedContactEndpoint m v x),ν (Ioi z)=
        ENNReal.ofReal (actualRadialJ m v x z/(1+curvature v x*z/(m : ℝ))^m)) ∧
      (∀ L : ℝ,0≤L →
        (∀ i,|(actualTangentMatrix_isHermitian m v hv x).eigenvalues i|≤L) →
        ∀ z∈Ico (0 : ℝ) (normalizedContactEndpoint m v x),z*L≤1/2 →
          (ν (Iic z)).toReal≤(2*(3 : ℝ)^m/(1/2 : ℝ)^m)*(z*L)^2) ∧
      ∀ G : ℝ → ℝ,Relaxation.IsWeight G → ∀ ε : ℝ,0<ε →
        Integrable (fun t => Relaxation.endpoint m (Relaxation.cutoffWeight G ε) (curvature v x) t) ν ∧
        (∫ t,Relaxation.endpoint m (Relaxation.cutoffWeight G ε) (curvature v x) t ∂ν)≤
          ∫ z in (0 : ℝ)..normalizedContactEndpoint m v x,literalActualRadialIntegrand m v G ε x z := by
  obtain ⟨hX,hX2⟩ := normalizedContactEndpoint_pos_le_two m v hv x (hpos x) hg
  simpa only [actualRadialJ,actualRadialM,literalActualRadialIntegrand] using
    exists_matrix_scalar_comparison_with_quadratic_tail hm (actualTangentMatrix_isHermitian m v hv x)
      (actualMixedVector m v x) (curvature v x) (normalizedNormalCurvature m v x)
      (normalizedContactEndpoint m v x)
      (actual_curvature_le_normalizedNormalCurvature m v x (hpos x) hg (htrace x).le)
      hX hX2 (actualTangentMatrix_trace m v hv x (hpos x) hg)
      (actual_normalizedContactEndpoint_posSemidef m v hv htrace x (hpos x) hg)

theorem actual_contact_minorant_radial_lower (m : ℕ) (hm : 2≤m)
    (v : Ambient (m+1) → ℝ) (hv : ContDiff ℝ ∞ v) (hpos : ∀ x,0<v x)
    (htrace : ∀ x,0<hessianTrace v x) (x : Ambient (m+1)) (hg : gradient v x≠0)
    {G B : ℝ → ℝ} (hG : Relaxation.IsWeight G)
    (C M : ℝ) (hC : 0≤C) (hM : 0≤M) (hGM : ∀ z∈Icc (0 : ℝ) 2,G z≤M)
    (hB : ∀ h,|B h|≤C*(1+|h|))
    (hminor : ∀ h t,Relaxation.EndpointAdmissible m h t → B h≤Relaxation.endpoint m G h t)
    (L ε ζ : ℝ) (hL : 0≤L)
    (hbound : ∀ i,|(actualTangentMatrix_isHermitian m v hv x).eigenvalues i|≤L)
    (hε : 0<ε) (hεζ : 2*ε≤ζ) (hζX : ζ<normalizedContactEndpoint m v x) (hζL : ζ*L≤1/2) :
    B (curvature v x)-4*(3 : ℝ)^(m-1)*M*ε-
      (2*C+M*3^m)*(1+|curvature v x|)*(2*(3 : ℝ)^m/(1/2 : ℝ)^m)*(ζ*L)^2≤
      ∫ z in (0 : ℝ)..normalizedContactEndpoint m v x,literalActualRadialIntegrand m v G ε x z := by
  obtain ⟨hX,hX2⟩ := normalizedContactEndpoint_pos_le_two m v hv x (hpos x) hg
  simpa only [actualRadialJ,actualRadialM,literalActualRadialIntegrand] using
    matrix_minorant_radial_lower hm (actualTangentMatrix_isHermitian m v hv x) (actualMixedVector m v x)
      (curvature v x) (normalizedNormalCurvature m v x) (normalizedContactEndpoint m v x)
      (actual_curvature_le_normalizedNormalCurvature m v x (hpos x) hg (htrace x).le)
      hX hX2 (actualTangentMatrix_trace m v hv x (hpos x) hg)
      (actual_normalizedContactEndpoint_posSemidef m v hv htrace x (hpos x) hg)
      hG C M hC hM hGM hB hminor L ε ζ hL hbound hε hεζ hζX hζL

end HarmonicMeasure.Contact
