module

public import HarmonicMeasure.SpatialPrefixRatios

@[expose] public section


/-! The final uniform positive successor-ratio conclusion of Lemma2.3 follows
from its actual positive-cylinder quotient bounds. List cons here appends the
next chronological digit, since PiNat.res stores its prefixes in reverse. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal Topology
namespace HarmonicMeasure.SelfSimilar.SimilaritySystem
variable {I X : Type*} [Fintype I] [MetricSpace X] [Nontrivial X] [CompleteSpace X]
variable [TopologicalSpace I] [DiscreteTopology I] [MeasurableSpace I] [BorelSpace I]
variable [MeasurableSpace X] [BorelSpace X]
variable (S : SimilaritySystem I X)

theorem word_image_attractorCylinder_singleton (w : List I) (i : I) :
    S.wordMap w '' S.attractorCylinder [i]=S.attractorCylinder (i::w) := by
  simp only [attractorCylinder,wordMap,Dilation.coe_comp,Dilation.coe_id,
    Function.id_comp,Set.image_image]
  rfl

theorem SpatialPrefixRatioComparison.exists_uniform_child_ratio
    {μ : Measure X} {a b : ℝ} (hpc : S.SpatialPrefixRatioComparison μ a b) (ha : 0<a) :
    ∃ pstar : ℝ,0<pstar ∧ ∀ (w : List I) (i : I),
      pstar≤μ.real (S.attractorCylinder (i::w))/μ.real (S.attractorCylinder w) := by
  classical
  let p : I → ℝ := fun i => μ.real (S.attractorCylinder [i])
  have hp (i : I) : 0<p i := hpc.prefix_pos [i]
  have hex (s : Finset I) : ∃ c : ℝ,0<c ∧ ∀ i∈s,c≤p i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by norm_num,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨c,hc,hcs⟩ := ih
      refine ⟨min (p i) c,lt_min (hp i) hc,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hcs j hjs)
  obtain ⟨c,hc,hci⟩ := hex Finset.univ
  refine ⟨a*c,mul_pos ha hc,?_⟩
  intro w i
  have hA : MeasurableSet (S.attractorCylinder [i]) :=
    (S.attractorCylinder_compact [i]).isClosed.measurableSet
  have hAK : S.attractorCylinder [i]⊆S.attractor := by
    rw [←S.attractor_inter_cylinderSet [i]]
    exact inter_subset_left
  have hcond := hpc.lower w (S.attractorCylinder [i]) hA hAK
  rw [S.word_image_attractorCylinder_singleton] at hcond
  exact (mul_le_mul_of_nonneg_left (hci i (Finset.mem_univ _)) ha.le).trans hcond

end HarmonicMeasure.SelfSimilar.SimilaritySystem
