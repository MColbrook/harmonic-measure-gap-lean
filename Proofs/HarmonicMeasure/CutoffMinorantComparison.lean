module

public import HarmonicMeasure.MatrixScalarTail
public import HarmonicMeasure.CutoffEndpointStability

@[expose] public section


/-! Quantified removal error for the literal radial cutoff. The exceptional
endpoint mass is an actual probability, bounded by the actual matrix tail.
The minorant is allowed to be Borel and discontinuous; only its displayed
pointwise bounds are used. No limit or global geometric inequality is assumed. -/

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped Topology BigOperators ComplexOrder

namespace HarmonicMeasure.Contact

theorem integral_lower_of_exceptional_set (ν : Measure ℝ)
    (hν : IsProbabilityMeasure ν) (R : ℝ → ℝ) (hR : Integrable R ν)
    (s : Set ℝ) (hs : MeasurableSet s) (b a D : ℝ)
    (hlower : ∀ᵐ t ∂ν, b-a-s.indicator (fun _ => D) t≤R t) :
    b-a-D*(ν s).toReal≤∫ t, R t ∂ν := by
  letI : IsProbabilityMeasure ν := hν
  have hc : Integrable (fun _ : ℝ => b-a) ν := integrable_const _
  have hi : Integrable (s.indicator (fun _ : ℝ => D)) ν :=
    (integrable_const D).indicator hs
  have hb := integral_mono_ae (hc.sub hi) hR hlower
  change (∫ t, (b-a)-s.indicator (fun _ => D) t ∂ν)≤∫ t, R t ∂ν at hb
  rw [integral_sub hc hi, integral_const, integral_indicator_const D hs] at hb
  simpa [smul_eq_mul, Measure.real, mul_comm] using hb

/-- Uniform endpoint stability and a global linear minorant bound give an
explicit expectation error. The only exceptional probability is ν(Iic ζ). -/
theorem cutoff_minorant_expectation {m : ℕ} (hm : 2≤m)
    {G B : ℝ → ℝ} (hG : Relaxation.IsWeight G)
    (C M : ℝ) (hC : 0≤C) (hM : 0≤M)
    (hGM : ∀ z ∈ Icc (0 : ℝ) 2, G z≤M)
    (hB : ∀ h, |B h|≤C*(1+|h|))
    (hminor : ∀ h t, Relaxation.EndpointAdmissible m h t → B h≤Relaxation.endpoint m G h t)
    (ν : Measure ℝ) (hν : IsProbabilityMeasure ν) (h : ℝ)
    (had : ∀ᵐ t ∂ν, Relaxation.EndpointAdmissible m h t)
    (ε ζ : ℝ) (hε : 0<ε) (hεζ : 2*ε≤ζ)
    (hR : Integrable (fun t => Relaxation.endpoint m (Relaxation.cutoffWeight G ε) h t) ν) :
    B h-4*(3 : ℝ)^(m-1)*M*ε-
      (2*C+M*3^m)*(1+|h|)*(ν (Iic ζ)).toReal≤
        ∫ t, Relaxation.endpoint m (Relaxation.cutoffWeight G ε) h t ∂ν := by
  apply integral_lower_of_exceptional_set ν hν _ hR (Iic ζ) measurableSet_Iic
  filter_upwards [had] with t ht
  by_cases hshort : t≤ζ
  · rw [indicator_of_mem (show t ∈ Iic ζ from hshort)]
    obtain ⟨K,hK⟩ := hG.lipschitz
    have hlo := Relaxation.uniform_cutoff_lower hm hK.continuousOn hG.nonnegative
      C M hC hM hGM hB hminor hε ht
    have hb := (abs_le.mp (hB h)).2
    have ha : 0≤4*(3 : ℝ)^(m-1)*M*ε := by positivity
    nlinarith
  · rw [indicator_of_notMem (show t ∉ Iic ζ from hshort),sub_zero]
    have hlong : 2*ε≤t := hεζ.trans (le_of_not_ge hshort)
    have hs := cutoff_endpoint_stability hm hG M hM hGM hε ht hlong
    linarith [hminor h t ht]

/-- The actual matrix radial integral bounds any admissible scalar minorant,
with explicit losses tending to zero as ε then ζ tend to zero on a region
with a common finite eigenvalue bound. -/
theorem matrix_minorant_radial_lower {m : ℕ} (hm : 2≤m)
    {T : Matrix (Fin m) (Fin m) ℝ} (hT : T.IsHermitian) (u : Fin m → ℝ)
    (h h₀ X : ℝ) (hh : h≤h₀) (hX : 0<X) (hX2 : X≤2)
    (htrace : T.trace = -h) (hEnd : (1-X • T).PosSemidef)
    {G B : ℝ → ℝ} (hG : Relaxation.IsWeight G)
    (C M : ℝ) (hC : 0≤C) (hM : 0≤M)
    (hGM : ∀ z ∈ Icc (0 : ℝ) 2, G z≤M)
    (hB : ∀ h, |B h|≤C*(1+|h|))
    (hminor : ∀ h t, Relaxation.EndpointAdmissible m h t → B h≤Relaxation.endpoint m G h t)
    (L ε ζ : ℝ) (hL : 0≤L) (hbound : ∀ i, |hT.eigenvalues i|≤L)
    (hε : 0<ε) (hεζ : 2*ε≤ζ) (hζX : ζ<X) (hζL : ζ*L≤1/2) :
    B h-4*(3 : ℝ)^(m-1)*M*ε-
      (2*C+M*3^m)*(1+|h|)*(2*(3 : ℝ)^m/(1/2 : ℝ)^m)*(ζ*L)^2≤
        ∫ z in (0 : ℝ)..X, radialIntegrand (Matrix.det (1-z • T))
          (mixedJacobian T u h₀ z) (Relaxation.cutoffWeight G ε z)
            (deriv (Relaxation.cutoffWeight G ε) z) z := by
  have hm1 : 1≤m := by omega
  obtain ⟨ν,hν,hs,had,htail,hsmall,hcomp⟩ :=
    exists_matrix_scalar_comparison_with_quadratic_tail hm1 hT u h h₀ X hh hX hX2 htrace hEnd
  obtain ⟨hR,hcompR⟩ := hcomp G hG ε hε
  have hζ0 : 0≤ζ := by linarith
  have hprob := hsmall L hL hbound ζ ⟨hζ0,hζX⟩ hζL
  have he := cutoff_minorant_expectation hm hG C M hC hM hGM hB hminor ν hν h had ε ζ hε hεζ hR
  have hD : 0≤(2*C+M*3^m)*(1+|h|) := by positivity
  have hp := mul_le_mul_of_nonneg_left hprob hD
  calc
    _ ≤ B h-4*(3 : ℝ)^(m-1)*M*ε-
      (2*C+M*3^m)*(1+|h|)*(ν (Iic ζ)).toReal := by nlinarith [hp]
    _ ≤ ∫ t, Relaxation.endpoint m (Relaxation.cutoffWeight G ε) h t ∂ν := he
    _ ≤ _ := hcompR


end HarmonicMeasure.Contact
