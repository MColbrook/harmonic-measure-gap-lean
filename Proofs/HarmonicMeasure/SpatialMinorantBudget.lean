module

public import HarmonicMeasure.UniformMatrixCutoff

@[expose] public section


/-! The global cutoff lower bound and the spatial good/bad-region aggregation
used in Proposition 5.1. All Bochner integrals retain explicit integrability. -/

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped Topology BigOperators ComplexOrder

namespace HarmonicMeasure.Contact

theorem matrix_radial_global_lower {m : ℕ} (hm : 2≤m)
    {T : Matrix (Fin m) (Fin m) ℝ} (hT : T.IsHermitian) (u : Fin m → ℝ)
    (h h₀ X : ℝ) (hh : h≤h₀) (hX : 0<X) (hX2 : X≤2)
    (htrace : T.trace = -h) (hEnd : (1-X • T).PosSemidef)
    {G B : ℝ → ℝ} (hG : Relaxation.IsWeight G)
    (C M : ℝ) (hC : 0≤C) (hM : 0≤M)
    (hGM : ∀ z ∈ Icc (0 : ℝ) 2, G z≤M)
    (hB : ∀ h, |B h|≤C*(1+|h|))
    (hminor : ∀ h t, Relaxation.EndpointAdmissible m h t → B h≤Relaxation.endpoint m G h t)
    (ε : ℝ) (hε : 0<ε) :
    -(C+M*3^m)*(1+|h|)≤
      ∫ z in (0 : ℝ)..X, radialIntegrand (Matrix.det (1-z • T))
        (mixedJacobian T u h₀ z) (Relaxation.cutoffWeight G ε z)
          (deriv (Relaxation.cutoffWeight G ε) z) z := by
  obtain ⟨ν,hν,hs,had,hcomp⟩ :=
    exists_matrix_scalar_comparison (by omega : 1≤m) hT u h h₀ X hh hX hX2 htrace hEnd
  letI : IsProbabilityMeasure ν := hν
  obtain ⟨hR,hupper⟩ := hcomp G hG ε hε
  obtain ⟨K,hK⟩ := hG.lipschitz
  have hlower : ∀ᵐ t ∂ν, -(C+M*3^m)*(1+|h|)≤
      Relaxation.endpoint m (Relaxation.cutoffWeight G ε) h t := by
    filter_upwards [had] with t ht
    exact Relaxation.uniform_cutoff_lower hm hK.continuousOn hG.nonnegative
      C M hC hM hGM hB hminor hε ht
  have hint := integral_mono_ae (integrable_const (-(C+M*3^m)*(1+|h|))) hR hlower
  have hb : -(C+M*3^m)*(1+|h|)≤
      ∫ t, Relaxation.endpoint m (Relaxation.cutoffWeight G ε) h t ∂ν := by
    simpa using hint
  exact hb.trans hupper

/-- The spatial loss on the complement of the good region is its actual
weighted first-moment profile. No inequality for a normalized limit law is
assumed, and signed source/minorant integrability is explicit. -/
theorem integral_minorant_le_source_add_good_bad_error
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (w b I h : α → ℝ) (A : Set α) (hA : MeasurableSet A)
    (γ D : ℝ) (hγ : 0≤γ) (hD : 0≤D)
    (hw : Integrable w μ) (hwb : Integrable (fun x => w x*b x) μ)
    (hwI : Integrable (fun x => w x*I x) μ)
    (hprofile : Integrable (fun x => w x*(1+|h x|)) μ)
    (hwnonneg : ∀ᵐ x ∂μ, 0≤w x)
    (hgood : ∀ᵐ x ∂μ, x∈A → b x-γ≤I x)
    (hbad : ∀ᵐ x ∂μ, x∉A → b x-D*(1+|h x|)≤I x) :
    (∫ x, w x*b x ∂μ)≤(∫ x, w x*I x ∂μ)+γ*(∫ x, w x ∂μ)+
      D*(∫ x in Aᶜ, w x*(1+|h x|) ∂μ) := by
  let e : α → ℝ := Aᶜ.indicator (fun x => w x*(1+|h x|))
  have he : Integrable e μ := hprofile.indicator hA.compl
  have hright : Integrable (fun x => w x*I x+γ*w x+D*e x) μ :=
    (hwI.add (hw.const_mul γ)).add (he.const_mul D)
  have hpoint : ∀ᵐ x ∂μ, w x*b x≤w x*I x+γ*w x+D*e x := by
    filter_upwards [hwnonneg,hgood,hbad] with x hx hg hb
    by_cases hxa : x∈A
    · have hmul := mul_le_mul_of_nonneg_left (hg hxa) hx
      have he0 : e x=0 := by simp [e,hxa]
      rw [he0,mul_zero,add_zero]
      nlinarith
    · have hmul := mul_le_mul_of_nonneg_left (hb hxa) hx
      have heq : e x=w x*(1+|h x|) := by simp [e,hxa]
      rw [heq]
      nlinarith [mul_nonneg hγ hx]
  have hint := integral_mono_ae hwb hright hpoint
  have heint : (∫ x, e x ∂μ)=∫ x in Aᶜ, w x*(1+|h x|) ∂μ :=
    integral_indicator hA.compl
  calc
    _ ≤ ∫ x, w x*I x+γ*w x+D*e x ∂μ := hint
    _ = (∫ x, w x*I x+γ*w x ∂μ)+(∫ x, D*e x ∂μ) :=
      integral_add (hwI.add (hw.const_mul γ)) (he.const_mul D)
    _ = ((∫ x, w x*I x ∂μ)+(∫ x, γ*w x ∂μ))+(∫ x, D*e x ∂μ) := by
      congr 1
      exact integral_add hwI (hw.const_mul γ)
    _ = _ := by rw [integral_const_mul,integral_const_mul,heint]


end HarmonicMeasure.Contact
