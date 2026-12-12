module

public import HarmonicMeasure.NormalizedApproximationTheorem
public import NormalizedCompactGlobalReduction
public import ExactDimensionExteriorConverse

@[expose] public section


/-! Both literal self-similar supremum identities of theorem1.3. The class
allows every positive parent-ball radius and every finite homothetic system
satisfying the manuscript's actual closed A-ball separation and open-ball
containment, with nonzero capacity and an exact-dimensional canonical law.
There is no auxiliary carrier-size restriction. Positive contraction ratios
are properties of the actual Dilation maps and SimilaritySystem.contracting.
The reverse inequality uses an actual exterior Brownian hitting law on its
connected component, not an absolute-continuity assertion on all components. -/
noncomputable section
set_option autoImplicit false
open Set Function Metric MeasureTheory Filter
open HarmonicMeasure.Potential HarmonicMeasure.SelfSimilar
open scoped NNReal ENNReal Topology
namespace HarmonicMeasure.Paper

def separatedSelfSimilarDimensionValues (d : ℕ) [NeZero d] (hd : 3 ≤ d) (A : ℝ) : Set ENNReal :=
  {u | ∃ (N : ℕ) (S : SimilaritySystem (Fin N) (Euclidean d)) (R : ℝ),0 < R ∧
    (∀ i x,S.maps i x=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • x) ∧
    S.attractor ⊆ ball (0 : Euclidean d) (R/2) ∧
    (∀ i,S.maps i '' closedBall (0 : Euclidean d) (A*R) ⊆ ball 0 R) ∧
    Pairwise (fun i j => Disjoint (S.maps i '' closedBall (0 : Euclidean d) (A*R))
      (S.maps j '' closedBall (0 : Euclidean d) (A*R))) ∧
    ∃ hcap : newtonianCapacityOn d S.attractor≠0,∃ s : NNReal,
      IsExactDimensional (canonicalEquilibriumProbability d hd S.attractor
        S.attractor_compact hcap : Measure (Euclidean d)) s ∧
      u=upperHausdorffDim (canonicalEquilibriumProbability d hd S.attractor
        S.attractor_compact hcap : Measure (Euclidean d))}

def separatedSelfSimilarDimensionSupENNReal (d : ℕ) [NeZero d] (hd : 3 ≤ d) (A : ℝ) : ENNReal :=
  sSup (separatedSelfSimilarDimensionValues d hd A)

def separatedSelfSimilarDimensionSup (d : ℕ) [NeZero d] (hd : 3 ≤ d) (A : ℝ) : ℝ :=
  (separatedSelfSimilarDimensionSupENNReal d hd A).toReal

theorem separatedSelfSimilarDimensionSupENNReal_le (d : ℕ) [NeZero d] (hd : 3 ≤ d) (A : ℝ) :
    separatedSelfSimilarDimensionSupENNReal d hd A ≤ HarmonicMeasure.Analytic.dimensionSupENNReal d := by
  apply sSup_le
  intro u hu
  rcases hu with ⟨N,S,R,hR,hHom,hHalf,hInto,hSep,hcap,s,hExact,hu⟩
  rw [hu]
  exact HarmonicMeasure.Analytic.exact_equilibrium_upperHausdorffDim_le_supENNReal
    d hd S.attractor S.attractor_compact hcap s hExact

theorem separatedSelfSimilarDimensionSupENNReal_ne_top
    (d : ℕ) [NeZero d] (hd : 3 ≤ d) (A : ℝ) :
    separatedSelfSimilarDimensionSupENNReal d hd A≠⊤ :=
  ne_top_of_le_ne_top (HarmonicMeasure.Analytic.dimensionSupENNReal_ne_top d)
    (separatedSelfSimilarDimensionSupENNReal_le d hd A)

theorem normalized_canonical_dimension_le_selfSimilar_sup
    (d : ℕ) [NeZero d] (hd : 3 ≤ d) (A : ℝ) (hA : 2 ≤ A)
    (E : Set (Euclidean d)) (hE : IsCompact E) (hcapE : newtonianCapacityOn d E≠0)
    (hQuarter : E ⊆ closedBall (0 : Euclidean d) (1/4)) :
    upperHausdorffDim (canonicalEquilibriumProbability d hd E hE hcapE : Measure (Euclidean d)) ≤ 
      separatedSelfSimilarDimensionSupENNReal d hd A := by
  obtain ⟨P⟩ := Approximation.exists_normalized_selfSimilar_approximation d hd E hE hcapE
    (fun x hx => mem_closedBall_zero_iff.mp (hQuarter hx)) (fun _ => A) (fun _ => hA)
  have hUpper (j : ℕ) : (P.dimension j : ENNReal) ≤ separatedSelfSimilarDimensionSupENNReal d hd A := by
    rw [←(P.exact_dimension j).2]
    apply le_sSup
    exact ⟨P.card j,P.system j,1,by norm_num,P.homotheties j,
      by simpa only [one_div] using P.half_ball j,
      by simpa only [mul_one] using P.into_prescribed j,
      by simpa only [mul_one] using P.separated_prescribed j,
      P.nonpolar j,P.dimension j,(P.exact_dimension j).1,rfl⟩
  have hLimit : liminf (fun j => (P.dimension j : ENNReal)) atTop ≤ 
      separatedSelfSimilarDimensionSupENNReal d hd A := by
    calc
      _  ≤  liminf (fun _ : ℕ => separatedSelfSimilarDimensionSupENNReal d hd A) atTop :=
        liminf_le_liminf (Eventually.of_forall hUpper)
      _ = _ := liminf_const _
  have h := P.dimension_liminf_ennreal.trans hLimit
  rwa [ENNReal.ofReal_toReal (upperHausdorffDim_euclidean_ne_top d _)] at h

theorem dimensionSupENNReal_eq_fixed_separation_selfSimilar_sup
    (d : ℕ) [NeZero d] (hd : 3 ≤ d) (A : ℝ) (hA : 2 ≤ A) :
    HarmonicMeasure.Analytic.dimensionSupENNReal d=separatedSelfSimilarDimensionSupENNReal d hd A := by
  apply le_antisymm
  · have hFinite := separatedSelfSimilarDimensionSupENNReal_ne_top d hd A
    have hReal : HarmonicMeasure.Analytic.dimensionSup d ≤ 
        (separatedSelfSimilarDimensionSupENNReal d hd A).toReal := by
      apply dimensionSup_le_of_normalized_compact_bound d hd _ ENNReal.toReal_nonneg
      intro E hE hcap hQuarter
      rw [ENNReal.ofReal_toReal hFinite]
      exact normalized_canonical_dimension_le_selfSimilar_sup d hd A hA E hE hcap hQuarter
    exact (ENNReal.toReal_le_toReal (HarmonicMeasure.Analytic.dimensionSupENNReal_ne_top d) hFinite).mp hReal
  · exact separatedSelfSimilarDimensionSupENNReal_le d hd A

theorem dimensionSup_eq_fixed_separation_selfSimilar_sup
    (d : ℕ) [NeZero d] (hd : 3 ≤ d) (A : ℝ) (hA : 2 ≤ A) :
    HarmonicMeasure.Analytic.dimensionSup d=separatedSelfSimilarDimensionSup d hd A := by
  unfold HarmonicMeasure.Analytic.dimensionSup separatedSelfSimilarDimensionSup
  rw [dimensionSupENNReal_eq_fixed_separation_selfSimilar_sup d hd A hA]

theorem dimensionSup_eq_selfSimilar_sup (d : ℕ) [NeZero d] (hd : 3 ≤ d) :
    HarmonicMeasure.Analytic.dimensionSup d=separatedSelfSimilarDimensionSup d hd 2 :=
  dimensionSup_eq_fixed_separation_selfSimilar_sup d hd 2 le_rfl

theorem geometric_family_positive_contractions
    (d : ℕ) [NeZero d] {N : ℕ} (S : SimilaritySystem (Fin N) (Euclidean d)) :
    ∀ i,0 < Dilation.ratio (S.maps i) ∧ Dilation.ratio (S.maps i) < 1 :=
  fun i => ⟨Dilation.ratio_pos (S.maps i),S.contracting i⟩

end HarmonicMeasure.Paper
