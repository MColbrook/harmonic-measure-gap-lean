module

public import ActualSpectralBounds
public import HarmonicMeasure.SpatialMinorantBudget

@[expose] public section


/-! One cutoff works on the actual good contact geometry. The inputs are
literal normalized Hessian control and existence of a genuine contact ball;
endpoint length, trace, semidefiniteness, curvature and eigenvalue bounds
are all derived. The global bad-region lower bound includes critical points. -/
noncomputable section
open Set Filter MeasureTheory Matrix
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace BigOperators ComplexOrder
namespace HarmonicMeasure.Contact

theorem exists_uniform_actual_contact_minorant_cutoff (m : ℕ) (hm : 2≤m)
    {G B : ℝ → ℝ} (hG : Relaxation.IsWeight G)
    (C M L x₀ γ : ℝ) (hC : 0≤C) (hM : 0≤M) (hL : 0≤L)
    (hx : 0<x₀) (hx2 : x₀≤2) (hγ : 0<γ)
    (hGM : ∀ z∈Icc (0 : ℝ) 2,G z≤M) (hB : ∀ h,|B h|≤C*(1+|h|))
    (hminor : ∀ h t,Relaxation.EndpointAdmissible m h t → B h≤Relaxation.endpoint m G h t) :
    ∃ ε₀ : ℝ,0<ε₀ ∧ ∀ ε : ℝ,0<ε → ε<ε₀ →
      ∀ (v : Ambient (m+1) → ℝ),ContDiff ℝ ∞ v → (∀ x,0<v x) →
        (∀ x,0<hessianTrace v x) → ∀ x : Ambient (m+1),gradient v x≠0 →
        ‖rawHessian v x‖/energyWeight v x≤L →
        (∃ r : ℝ,r∈contactRadii (m+1) v x ∧ r≤1 ∧ x₀≤r*‖gradient v x‖/v x) →
        B (curvature v x)-γ≤∫ z in (0 : ℝ)..normalizedContactEndpoint m v x,literalActualRadialIntegrand m v G ε x z := by
  obtain ⟨ε₀,hε₀,hAll⟩ := exists_uniform_matrix_minorant_cutoff hm hG C M ((m : ℝ)*L) ((m : ℝ)^2*L) x₀ γ
    hC hM (by positivity) (by positivity) hx hγ hGM hB hminor
  refine ⟨ε₀,hε₀,?_⟩
  intro ε hε he v hv hpos htrace x hg hRatio hContact
  obtain ⟨r,hr,hr1,hScale⟩ := hContact
  have hX := normalizedContactEndpoint_lower_of_contact m v x (hpos x) hr hr1 hx2 hScale
  simpa only [actualRadialJ,actualRadialM,literalActualRadialIntegrand] using
    hAll ε hε he (actualTangentMatrix m v x) (actualTangentMatrix_isHermitian m v hv x)
      (actualMixedVector m v x) (curvature v x) (normalizedNormalCurvature m v x) (normalizedContactEndpoint m v x)
      (actual_curvature_le_normalizedNormalCurvature m v x (hpos x) hg (htrace x).le)
      hX (min_le_left _ _)
      (actual_curvature_abs_bound_of_hessian_ratio m v hv x (hpos x) hg L hRatio)
      (actualTangentMatrix_trace m v hv x (hpos x) hg)
      (actual_normalizedContactEndpoint_posSemidef m v hv htrace x (hpos x) hg)
      (actual_eigenvalues_bound_of_hessian_ratio m v hv x (hpos x) hg L hL hRatio)

theorem actual_contact_radial_global_lower (m : ℕ) (hm : 2≤m)
    (v : Ambient (m+1) → ℝ) (hv : ContDiff ℝ ∞ v) (hpos : ∀ x,0<v x)
    (htrace : ∀ x,0<hessianTrace v x) (x : Ambient (m+1))
    {G B : ℝ → ℝ} (hG : Relaxation.IsWeight G)
    (C M : ℝ) (hC : 0≤C) (hM : 0≤M) (hGM : ∀ z∈Icc (0 : ℝ) 2,G z≤M)
    (hB : ∀ h,|B h|≤C*(1+|h|))
    (hminor : ∀ h t,Relaxation.EndpointAdmissible m h t → B h≤Relaxation.endpoint m G h t)
    (ε : ℝ) (hε : 0<ε) :
    -(C+M*3^m)*(1+|curvature v x|)≤
      ∫ z in (0 : ℝ)..normalizedContactEndpoint m v x,literalActualRadialIntegrand m v G ε x z := by
  by_cases hg : gradient v x=0
  · have hX : normalizedContactEndpoint m v x=0 := by
      simp [normalizedContactEndpoint,normalizedRadius,energyWeight,pointWeight,hg]
    rw [hX,intervalIntegral.integral_same]
    have hNN : 0≤(C+M*3^m)*(1+|curvature v x|) := by positivity
    nlinarith
  · obtain ⟨hX,hX2⟩ := normalizedContactEndpoint_pos_le_two m v hv x (hpos x) hg
    simpa only [actualRadialJ,actualRadialM,literalActualRadialIntegrand] using
      matrix_radial_global_lower hm (actualTangentMatrix_isHermitian m v hv x) (actualMixedVector m v x)
        (curvature v x) (normalizedNormalCurvature m v x) (normalizedContactEndpoint m v x)
        (actual_curvature_le_normalizedNormalCurvature m v x (hpos x) hg (htrace x).le)
        hX hX2 (actualTangentMatrix_trace m v hv x (hpos x) hg)
        (actual_normalizedContactEndpoint_posSemidef m v hv htrace x (hpos x) hg)
        hG C M hC hM hGM hB hminor ε hε

end HarmonicMeasure.Contact
