module

public import CanonicalCoarsePrefix
public import CanonicalFirstCylinderPositive
public import HarmonicMeasure.SpatialPrefixPositivity

@[expose] public section


/-! Genuine uniform adjacent-prefix mass bounds. The generic multiplication
lemma is applied to the already proved actual canonical coarse comparison
and the already proved actual first-cylinder positivity. In particular no
positive-cylinder premise is retained in the canonical theorem below. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Metric
open HarmonicMeasure.Potential HarmonicMeasure.SelfSimilar HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Heat
variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]

theorem uniform_child_mass_of_coarse_comparison (d : ℕ) [NeZero d]
    (S : SimilaritySystem I (Ambient d)) (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    {a b : ℝ} (hpc : S.SpatialPrefixComparison μ a b) (ha : 0<a)
    (hfirst : ∀ i,0<μ.real (S.attractorCylinder [i])) :
    ∃ pstar : ℝ,0<pstar ∧ pstar≤1 ∧ ∀ (i : I) (w : List I),
      pstar*μ.real (S.attractorCylinder w)≤μ.real (S.attractorCylinder (i::w)) := by
  classical
  /- The finite-minimum argument reuses SpatialPrefixPositivity.lean,
  SHA256 3647e44df2049b400e743eadd3cb94b5355eb3b28dab2fcef5062b95712694ae.
  Here only first-cylinder positivity is needed; no quotient is taken. -/
  let p : I→ℝ := fun i=>μ.real (S.attractorCylinder [i])
  have hex (s : Finset I) : ∃ c : ℝ,0<c ∧ ∀ i∈s,c≤p i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by norm_num,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨c,hc,hcs⟩ := ih
      refine ⟨min (p i) c,lt_min (hfirst i) hc,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hcs j hjs)
  obtain ⟨c,hc,hci⟩ := hex Finset.univ
  refine ⟨min 1 (a*c),lt_min zero_lt_one (mul_pos ha hc),min_le_left _ _,?_⟩
  intro i w
  have hA : MeasurableSet (S.attractorCylinder [i]) := (S.attractorCylinder_compact [i]).isClosed.measurableSet
  have hAK : S.attractorCylinder [i]⊆S.attractor := by
    rw [←S.attractor_inter_cylinderSet [i]]
    exact inter_subset_left
  have hh := hpc.lower w (S.attractorCylinder [i]) hA hAK
  rw [S.word_image_attractorCylinder_singleton] at hh
  have hR : a*μ.real (S.attractorCylinder w)*μ.real (S.attractorCylinder [i])≤
      μ.real (S.attractorCylinder (i::w)) := by
    have ht := ENNReal.toReal_mono (measure_ne_top μ _) hh
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal ha.le,Measure.real_def] using ht
  have hCoeff : min 1 (a*c)≤a*μ.real (S.attractorCylinder [i]) :=
    (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (hci i (Finset.mem_univ _)) ha.le)
  calc
    _ ≤ (a*μ.real (S.attractorCylinder [i]))*μ.real (S.attractorCylinder w) :=
      mul_le_mul_of_nonneg_right hCoeff ENNReal.toReal_nonneg
    _ = a*μ.real (S.attractorCylinder w)*μ.real (S.attractorCylinder [i]) := by ring
    _ ≤ μ.real (S.attractorCylinder (i::w)) := hR

theorem canonical_uniform_child_mass_lower_bound (d : ℕ) [NeZero d] (hd : 3≤d)
    (S : SimilaritySystem I (Ambient d))
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Ambient d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Ambient d) (1/2))
    (hInto : ∀ i,MapsTo (S.maps i) (closedBall (0 : Ambient d) 1) (closedBall 0 1))
    (hcap : newtonianCapacityOn d S.attractor≠0) :
    ∃ pstar : ℝ,0<pstar ∧ pstar≤1 ∧ ∀ (i : I) (w : List I),
      pstar*(canonicalEquilibriumProbability d hd S.attractor S.attractor_compact hcap : Measure (Ambient d)).real
        (S.attractorCylinder w)≤
      (canonicalEquilibriumProbability d hd S.attractor S.attractor_compact hcap : Measure (Ambient d)).real
        (S.attractorCylinder (i::w)) := by
  obtain ⟨Q,hQ,hpc⟩ := exists_canonical_coarse_spatial_prefix_comparison d hd S hHom hB hHalf hcap
  exact uniform_child_mass_of_coarse_comparison d S _ hpc (inv_pos.mpr (lt_of_lt_of_le zero_lt_one hQ))
    (canonicalProbability_first_cylinder_pos d hd S hHom hB hHalf hInto hcap)

end HarmonicMeasure.Heat
