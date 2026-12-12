module

public import ActualCodedScalarBound
public import CodedCanonicalPrefix
public import CanonicalSelfSimilarDimension
public import HarmonicMeasure.Relaxation.Cubic
public import HarmonicMeasure.Relaxation.ExpSharp

@[expose] public section


/-! Unconditional self-similar dimension bounds for the actual canonical
equilibrium probability. The symbolic minimizing law, exact dimension, coarse
prefix comparison, positive child masses, heat estimates, trimming and
minorant numerator are all derived. No desired dimension/entropy/PDE/contact
estimate is assumed. The all-domain application remains the separate
approximation theorem. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Metric
open HarmonicMeasure.Potential HarmonicMeasure.SelfSimilar HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Paper
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]

theorem canonical_selfSimilar_relaxation_bound (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))
    (hd : 3≤d)
    (hHom : ∀i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ)•y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (hInto : ∀i,S.maps i '' closedBall (0 : Euclidean d) 2⊆ball (0 : Euclidean d) 1)
    (hcap : newtonianCapacityOn d S.attractor≠0) :
    (upperHausdorffDim
      (canonicalEquilibriumProbability d hd S.attractor S.attractor_compact hcap : Measure (Euclidean d))).toReal≤
        (d : ℝ)-1+Relaxation.value (d-1) := by
  obtain ⟨z,hz⟩ := nonempty_of_newtonianCapacityOn_ne_zero d S.attractor hcap
  change ∃code : ℕ→I,S.coding code=z at hz
  obtain ⟨code,_hCodePoint⟩ := hz
  letI : Nonempty I := ⟨code 0⟩
  obtain ⟨ν,s,hν,hCode,hE,hExact,hDim,_hsSup⟩ :=
    exists_canonical_selfSimilar_coded_exact_dimension d S hd hHom hB hHalf hcap
  letI : IsProbabilityMeasure ν := hν
  have hInto' : ∀i,MapsTo (S.maps i) (closedBall (0 : Euclidean d) 1) (closedBall 0 1) := by
    intro i x hx
    exact ball_subset_closedBall (hInto i ⟨x,closedBall_subset_closedBall (by norm_num) hx,rfl⟩)
  obtain ⟨p,hp,hp1,hLower⟩ := Heat.coded_minimizer_uniform_child_mass_lower_bound d hd S hHom hB
    hHalf hInto' hcap ν hE
  have hs : (s : ℝ)≤(d : ℝ)-1+Relaxation.value (d-1) := by
    by_cases hsg : (d : ℝ)-1<(s : ℝ)
    · exact Annular.actual_coded_scalar_bound d S hd hHom hB hHalf hInto ν hcap hE p hp hp1
        hLower hExact hsg
    · have hm : 2≤d-1 := by omega
      have hvalue : 0<Relaxation.value (d-1) :=
        (Obstruction.lowerBound_pos (m := d-1) hm).trans_le (Relaxation.lowerBound_le_value hm)
      linarith
  rw [←hCode,hDim,ENNReal.coe_toReal]
  exact hs

theorem canonical_selfSimilar_strict_exp_bound (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))
    (hd : 3≤d)
    (hHom : ∀i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ)•y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (hInto : ∀i,S.maps i '' closedBall (0 : Euclidean d) 2⊆ball (0 : Euclidean d) 1)
    (hcap : newtonianCapacityOn d S.attractor≠0) :
    (upperHausdorffDim
      (canonicalEquilibriumProbability d hd S.attractor S.attractor_compact hcap : Measure (Euclidean d))).toReal<
        (d : ℝ)-1+Real.exp (-2) := by
  have h := canonical_selfSimilar_relaxation_bound d S hd hHom hB hHalf hInto hcap
  have hvalue := Relaxation.value_lt_exp (m := d-1) (by omega)
  change Relaxation.value (d-1)<Real.exp (-2) at hvalue
  linarith

theorem canonical_selfSimilar_finite_root_bound (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))
    (hd : 3≤d)
    (hHom : ∀i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ)•y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (hInto : ∀i,S.maps i '' closedBall (0 : Euclidean d) 2⊆ball (0 : Euclidean d) 1)
    (hcap : newtonianCapacityOn d S.attractor≠0) :
    (upperHausdorffDim
      (canonicalEquilibriumProbability d hd S.attractor S.attractor_compact hcap : Measure (Euclidean d))).toReal≤
        (d : ℝ)-2+(1-positiveRoot ((d-1 : ℕ) : ℝ) (Real.exp (-2)))⁻¹ := by
  have h := canonical_selfSimilar_relaxation_bound d S hd hHom hB hHalf hInto hcap
  have hm : 2≤d-1 := by omega
  have hroot := Relaxation.value_le_root (m := d-1) hm
  let t : ℝ := positiveRoot ((d-1 : ℕ) : ℝ) (Real.exp (-2))
  have hmpos : (0 : ℝ)<((d-1 : ℕ) : ℝ) := by exact_mod_cast (show 0<d-1 by omega)
  have hthreshold := positive_root_lt_threshold hmpos (Real.exp_pos (-2))
  have hratio : Real.exp (-2)/(1+Real.exp (-2))<1 :=
    (div_lt_one (by positivity : 0<1+Real.exp (-2))).mpr (by linarith)
  have ht : t<1 := hthreshold.trans hratio
  have hroot' : Relaxation.value (d-1)≤t/(1-t) := hroot
  calc
    _ ≤ (d : ℝ)-1+t/(1-t) := h.trans (add_le_add le_rfl hroot')
    _ = (d : ℝ)-2+(1-t)⁻¹ := by field_simp [ne_of_gt (sub_pos.mpr ht)] <;> ring

theorem canonical_selfSimilar_dimension_three_bound (S : SimilaritySystem I (Euclidean 3))
    (hHom : ∀i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ)•y)
    (hB : ball (0 : Euclidean 3) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean 3) (1/2))
    (hInto : ∀i,S.maps i '' closedBall (0 : Euclidean 3) 2⊆ball (0 : Euclidean 3) 1)
    (hcap : newtonianCapacityOn 3 S.attractor≠0) :
    (upperHausdorffDim
      (canonicalEquilibriumProbability 3 (by decide) S.attractor S.attractor_compact hcap : Measure (Euclidean 3))).toReal<
        (102 : ℝ)/49 := by
  have h := canonical_selfSimilar_relaxation_bound 3 S (by decide) hHom hB hHalf hInto hcap
  have hvalue := Relaxation.dimension_three_upper
  norm_num at h
  linarith

theorem exists_canonical_selfSimilar_relaxation_dimension (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))
    (hd : 3≤d)
    (hHom : ∀i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ)•y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (hInto : ∀i,S.maps i '' closedBall (0 : Euclidean d) 2⊆ball (0 : Euclidean d) 1)
    (hcap : newtonianCapacityOn d S.attractor≠0) :
    ∃s : NNReal,IsExactDimensional
      (canonicalEquilibriumProbability d hd S.attractor S.attractor_compact hcap : Measure (Euclidean d)) s ∧
      upperHausdorffDim
        (canonicalEquilibriumProbability d hd S.attractor S.attractor_compact hcap : Measure (Euclidean d))=(s : ℝ≥0∞) ∧
      (s : ℝ)≤(d : ℝ)-1+Relaxation.value (d-1) := by
  obtain ⟨s,hExact,hDim⟩ := exists_canonical_selfSimilar_exact_dimension d S hd hHom hB hHalf hcap
  have h := canonical_selfSimilar_relaxation_bound d S hd hHom hB hHalf hInto hcap
  rw [hDim,ENNReal.coe_toReal] at h
  exact ⟨s,hExact,hDim,h⟩

end HarmonicMeasure.Paper
