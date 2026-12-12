module

public import SourceAnnularGoodRegion
public import UniformAnnularTangentRadius

@[expose] public section


/-!
The word determining an open annulus is unique. Disjoint first-generation balls and injectivity give the word-by-word tangent radius in Lemma 4.3.
-/
noncomputable section
open Filter Set MeasureTheory Metric
open HarmonicMeasure.SelfSimilar HarmonicMeasure.Reduction HarmonicMeasure.Contact
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace
namespace HarmonicMeasure.Annular
open Potential
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096
variable {I : Type*} [Fintype I] [Nonempty I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]
variable (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))

theorem wordMap_append_singleton_apply (w : List I) (i : I) (x : Euclidean d) :
    S.wordMap (w++[i]) x = S.maps i (S.wordMap w x) := by
  simp only [SimilaritySystem.wordMap_append,SimilaritySystem.wordMap,
    Dilation.coe_comp,Dilation.coe_id,Function.comp_apply,id_eq]

theorem word_parentAnnulus_last_child
    (hInto : ∀ i,MapsTo (S.maps i) (closedBall (0 : Euclidean d) 1) (closedBall 0 1))
    (w : List I) (i : I) {x : Euclidean d}
    (hx : x∈S.wordMap (w++[i]) '' parentAnnulus d S) :
    x∈S.maps i '' closedBall (0 : Euclidean d) 1 := by
  obtain ⟨y,hy,hyx⟩ := hx
  refine ⟨S.wordMap w y,wordMap_into_unit_ball d S hInto w (ball_subset_closedBall hy.1),?_⟩
  simpa only [wordMap_append_singleton_apply d S] using hyx

theorem word_parentAnnulus_unique
    (hCarrier : closedBall (0 : Euclidean d) 1 ⊆ S.carrier)
    (hInto : ∀ i,MapsTo (S.maps i) (closedBall (0 : Euclidean d) 1) (closedBall 0 1))
    (u v : List I) (x : Euclidean d)
    (hu : x∈S.wordMap u '' parentAnnulus d S)
    (hv : x∈S.wordMap v '' parentAnnulus d S) : u=v := by
  classical
  have hMain : ∀ u v : List I,∀ x : Euclidean d,
      x∈S.wordMap u '' parentAnnulus d S →
      x∈S.wordMap v '' parentAnnulus d S → u=v := by
    intro u
    induction u using List.reverseRecOn with
    | nil =>
      intro v x hu hv
      have hxA : x∈parentAnnulus d S := by
        simpa only [SimilaritySystem.wordMap,Dilation.coe_id,Set.image_id] using hu
      cases hvr : v.reverse with
      | nil =>
        have hvnil : v=[] := by
          simpa only [List.reverse_nil,List.reverse_reverse] using congrArg List.reverse hvr
        exact hvnil.symm
      | cons i l =>
        have hvapp : v=l.reverse++[i] := by
          simpa only [List.reverse_cons,List.reverse_reverse] using congrArg List.reverse hvr
        rw [hvapp] at hv
        have hxChild := word_parentAnnulus_last_child d S hInto l.reverse i hv
        exact (hxA.2 (mem_iUnion.mpr ⟨i,hxChild⟩)).elim
    | append_singleton u i ih =>
      intro v x hu hv
      cases hvr : v.reverse with
      | nil =>
        have hvnil : v=[] := by
          simpa only [List.reverse_nil,List.reverse_reverse] using congrArg List.reverse hvr
        rw [hvnil] at hv
        have hxA : x∈parentAnnulus d S := by
          simpa only [SimilaritySystem.wordMap,Dilation.coe_id,Set.image_id] using hv
        have hxChild := word_parentAnnulus_last_child d S hInto u i hu
        exact (hxA.2 (mem_iUnion.mpr ⟨i,hxChild⟩)).elim
      | cons j l =>
        have hvapp : v=l.reverse++[j] := by
          simpa only [List.reverse_cons,List.reverse_reverse] using congrArg List.reverse hvr
        rw [hvapp] at hv ⊢
        by_cases hij : i=j
        · subst j
          obtain ⟨y,hy,hyx⟩ := hu
          obtain ⟨z,hz,hzx⟩ := hv
          have hyz : S.wordMap u y=S.wordMap l.reverse z := by
            apply Dilation.injective (S.maps i)
            simpa only [wordMap_append_singleton_apply d S] using hyx.trans hzx.symm
          have huv : u=l.reverse := ih l.reverse (S.wordMap u y) ⟨y,hy,rfl⟩ ⟨z,hz,hyz.symm⟩
          exact congrArg (fun w : List I => w++[i]) huv
        · have hxI := word_parentAnnulus_last_child d S hInto u i hu
          have hxJ := word_parentAnnulus_last_child d S hInto l.reverse j hv
          have hDisj : Disjoint (S.maps i '' closedBall (0 : Euclidean d) 1)
              (S.maps j '' closedBall (0 : Euclidean d) 1) :=
            (S.separated hij).mono (image_mono hCarrier) (image_mono hCarrier)
          exact ((Set.disjoint_left.mp hDisj) hxI hxJ).elim
  exact hMain u v x hu hv

theorem paper_good_region_at_word
    (hCarrier : closedBall (0 : Euclidean d) 1 ⊆ S.carrier)
    (hInto : ∀ i,MapsTo (S.maps i) (closedBall (0 : Euclidean d) 1) (closedBall 0 1))
    (ν : Measure (ℕ→I)) (ρ : ℝ) (hρ : 0 < ρ) (β : ℝ)
    (w : List I) (y : Euclidean d) (hy : y∈parentAnnulus d S)
    (hGood : S.wordMap w y∈paperAnnularGoodRegion d S ν ρ hρ β) :
    w∈aboveScaleFinset S ρ hρ ∧
      β≤‖gradient (normalizedHeatVacancy d S ν w (wordHeatTime S ρ w)) y‖ := by
  obtain ⟨u,hGood⟩ := mem_iUnion.mp hGood
  obtain ⟨hu,z,hz,hzy⟩ := mem_iUnion.mp hGood
  have huw : u=w := word_parentAnnulus_unique d S hCarrier hInto u w (S.wordMap w y)
    ⟨z,hz.1,hzy⟩ ⟨y,hy,rfl⟩
  subst u
  have hEq : z=y := Dilation.injective (S.wordMap w) hzy
  subst z
  exact ⟨hu,hz.2⟩

theorem paper_good_region_uniform_tangent_radius (hd : 3 ≤ d)
    (hHom : ∀i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ)•y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (hInto : ∀i,S.maps i '' closedBall (0 : Euclidean d) 2⊆ball (0 : Euclidean d) 1)
    (ν : Measure (ℕ→I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (p : ℝ) (hp : 0<p) (hp1 : p≤1)
    (hlower : ∀i w,p*(S.codedMeasure ν).real (S.attractorCylinder w)≤
      (S.codedMeasure ν).real (S.attractorCylinder (i::w)))
    (β : ℝ) (hβ : 0<β) :
    ∃ L κ c : ℝ,0 ≤ L ∧ 0 < κ ∧ κ ≤ 1 ∧ 0 < c ∧
      ∀ ρ : ℝ,∀ hρ : 0 < ρ,∀ w : List I,∀ x : Euclidean d,
        x∈paperAnnularGoodRegion d S ν ρ hρ β →
        x∈S.wordMap w '' parentAnnulus d S →
        let v := normalizedHeatVacancy d S ν [] (ρ^2)
        ‖rawHessian v x‖≤L*energyWeight v x ∧
        ‖rawHessian v x‖/energyWeight v x≤L ∧
        c≤(S.wordRatio w : ℝ)*‖gradient v x‖/v x ∧
        (S.wordRatio w : ℝ)*κ∈contactRadii d v x ∧
        (S.wordRatio w : ℝ)*κ≤1 := by
  obtain ⟨L,κ,c,hL,hκ,hκ1,hc,hAt⟩ := actual_annular_uniform_tangent_radius d S hd hHom
    hB hHalf hInto ν hcap hE p hp hp1 hlower β hβ
  have hCarrier : closedBall (0 : Euclidean d) 1 ⊆ S.carrier := by
    intro x hx
    exact hB (closedBall_subset_ball (by norm_num : (1 : ℝ)<2) hx)
  have hInto1 : ∀ i,MapsTo (S.maps i) (closedBall (0 : Euclidean d) 1) (closedBall 0 1) := by
    intro i x hx
    exact ball_subset_closedBall (hInto i ⟨x,closedBall_subset_closedBall (by norm_num) hx,rfl⟩)
  refine ⟨L,κ,c,hL,hκ,hκ1,hc,?_⟩
  intro ρ hρ w x hxGood hxAnnulus
  obtain ⟨y,hy,rfl⟩ := hxAnnulus
  have hMatch := paper_good_region_at_word d S hCarrier hInto1 ν ρ hρ β w y hy hxGood
  have hw : ρ<(S.wordRatio w : ℝ) := (mem_aboveScaleFinset S hρ w).mp hMatch.1
  have hGrad : β≤‖gradient (normalizedHeatVacancy d S ν w (ρ^2/(S.wordRatio w : ℝ)^2)) y‖ := by
    simpa only [wordHeatTime] using hMatch.2
  exact hAt ρ hρ w hw y (subset_closure hy) hGrad

end HarmonicMeasure.Annular
