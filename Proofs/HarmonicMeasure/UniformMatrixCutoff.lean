module

public import HarmonicMeasure.CutoffMinorantComparison

@[expose] public section


/-! One radial cutoff works uniformly on a good region with a common positive
endpoint lower bound and finite curvature/eigenvalue bounds. All parameter
choices and errors are proved explicitly in the kernel. -/

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped Topology BigOperators ComplexOrder

namespace HarmonicMeasure.Contact

theorem exists_uniform_cutoff_parameters (A Q L x₀ γ : ℝ)
    (hA : 0≤A) (hQ : 0≤Q) (hL : 0≤L) (hx : 0<x₀) (hγ : 0<γ) :
    ∃ ζ ε₀ : ℝ, 0<ζ ∧ ζ<x₀ ∧ ζ*L≤1/2 ∧ 0<ε₀ ∧
      ∀ ε : ℝ, 0<ε → ε<ε₀ → 2*ε≤ζ ∧ A*ε+Q*ζ^2≤γ := by
  let ζ := min (x₀/2) (min 1 (min (1/(2*(L+1))) (γ/(2*(Q+1)))))
  have hz : 0<ζ := by dsimp [ζ]; positivity
  have hzx : ζ≤x₀/2 := min_le_left _ _
  have hz1 : ζ≤1 := (min_le_right _ _).trans (min_le_left _ _)
  have hzL : ζ≤1/(2*(L+1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hzQ : ζ≤γ/(2*(Q+1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hzLm : ζ*(2*(L+1))≤1 := (le_div_iff₀ (by positivity)).mp hzL
  have hzQm : ζ*(2*(Q+1))≤γ := (le_div_iff₀ (by positivity)).mp hzQ
  have hzsq : ζ^2≤ζ := by nlinarith
  have hQsq : Q*ζ^2≤γ/2 := by
    have hb := mul_le_mul_of_nonneg_left hzsq hQ
    nlinarith
  let ε₀ := min (ζ/2) (γ/(2*(A+1)))
  have he : 0<ε₀ := by dsimp [ε₀]; positivity
  have hzLhalf : ζ*L≤1/2 := by nlinarith
  refine ⟨ζ,ε₀,hz,by linarith,hzLhalf,he,?_⟩
  intro ε hε hε₀
  have hez : ε≤ζ/2 := hε₀.le.trans (min_le_left _ _)
  have heA : ε≤γ/(2*(A+1)) := hε₀.le.trans (min_le_right _ _)
  have heAm := (le_div_iff₀ (by positivity : 0<2*(A+1))).mp heA
  constructor <;> nlinarith

/-- The good-region scalar comparison has a single ε₀, before the actual
matrix, curvature, mixed vector, and endpoint are quantified. -/
theorem exists_uniform_matrix_minorant_cutoff {m : ℕ} (hm : 2≤m)
    {G B : ℝ → ℝ} (hG : Relaxation.IsWeight G)
    (C M H L x₀ γ : ℝ) (hC : 0≤C) (hM : 0≤M) (hH : 0≤H) (hL : 0≤L)
    (hx : 0<x₀) (hγ : 0<γ)
    (hGM : ∀ z ∈ Icc (0 : ℝ) 2, G z≤M)
    (hB : ∀ h, |B h|≤C*(1+|h|))
    (hminor : ∀ h t, Relaxation.EndpointAdmissible m h t → B h≤Relaxation.endpoint m G h t) :
    ∃ ε₀ : ℝ, 0<ε₀ ∧ ∀ ε : ℝ, 0<ε → ε<ε₀ →
      ∀ (T : Matrix (Fin m) (Fin m) ℝ) (hT : T.IsHermitian) (u : Fin m → ℝ)
        (h h₀ X : ℝ), h≤h₀ → x₀≤X → X≤2 → |h|≤H →
        T.trace = -h → (1-X • T).PosSemidef → (∀ i, |hT.eigenvalues i|≤L) →
        B h-γ≤∫ z in (0 : ℝ)..X, radialIntegrand (Matrix.det (1-z • T))
          (mixedJacobian T u h₀ z) (Relaxation.cutoffWeight G ε z)
            (deriv (Relaxation.cutoffWeight G ε) z) z := by
  let A : ℝ := 4*(3 : ℝ)^(m-1)*M
  let K : ℝ := 2*(3 : ℝ)^m/(1/2 : ℝ)^m
  let D : ℝ := (2*C+M*3^m)*(1+H)
  let Q : ℝ := D*K*L^2
  have hA : 0≤A := by dsimp [A]; positivity
  have hK : 0≤K := by dsimp [K]; positivity
  have hD : 0≤D := by dsimp [D]; positivity
  have hQ : 0≤Q := by dsimp [Q]; positivity
  obtain ⟨ζ,ε₀,hζ,hζx,hζL,hε₀,herr⟩ :=
    exists_uniform_cutoff_parameters A Q L x₀ γ hA hQ hL hx hγ
  refine ⟨ε₀,hε₀,?_⟩
  intro ε hε he T hT u h h₀ X hh hxX hX2 hhH htrace hEnd hbound
  obtain ⟨hεζ,herror⟩ := herr ε hε he
  have hX : 0<X := hx.trans_le hxX
  have hbase := matrix_minorant_radial_lower hm hT u h h₀ X hh hX hX2 htrace hEnd
    hG C M hC hM hGM hB hminor L ε ζ hL hbound hε hεζ (hζx.trans_le hxX) hζL
  have hDh : (2*C+M*3^m)*(1+|h|)≤D := by
    dsimp [D]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hsmall : (2*C+M*3^m)*(1+|h|)*K*(ζ*L)^2≤Q*ζ^2 := by
    calc
      _ ≤ D*K*(ζ*L)^2 := by gcongr
      _ = Q*ζ^2 := by dsimp [Q]; ring
  change A*ε+Q*ζ^2≤γ at herror
  change B h-A*ε-(2*C+M*3^m)*(1+|h|)*K*(ζ*L)^2≤_ at hbase
  linarith


end HarmonicMeasure.Contact
