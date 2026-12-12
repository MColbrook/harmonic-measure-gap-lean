module

public import AnnularTerminalLoss
public import AnnularPhysicalCover
public import FiniteCoverIntegral

@[expose] public section


/-! Genuine uniform local C3 estimates for every word and every heat time
in (0,1], including a common open neighbourhood of the literal annular core.
The same actual hypotheses as the manuscript normalization are used. -/
noncomputable section
open Filter Set MeasureTheory Metric
open HarmonicMeasure.SelfSimilar HarmonicMeasure.Contact HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology ContDiff Laplacian BoundedContinuousFunction
namespace HarmonicMeasure.Annular
open Potential
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096
variable {I : Type*} [Fintype I] [Nonempty I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]
variable (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))

theorem actual_unit_ball_bad_loss_log_budget (hd : 3≤d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (hInto : ∀ i,MapsTo (S.maps i) (closedBall (0 : Euclidean d) 1) (closedBall 0 1))
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (p : ℝ) (hp : 0<p) (hp1 : p≤1)
    (hlower : ∀ i w,p*(S.codedMeasure ν).real (S.attractorCylinder w)≤
      (S.codedMeasure ν).real (S.attractorCylinder (i::w))) :
    ∃ M : ℝ,0≤M ∧ ∀ ε : ℝ,0<ε → ∃ C : ℝ,1≤C ∧ ∀ ρ : ℝ,0<ρ → ρ<1 →
      let v := normalizedHeatVacancy d S ν [] (ρ^2)
      let D := {y : Euclidean d | C*energyWeight v y<‖rawHessian v y‖}
      IntegrableOn (fun x => energyWeight v x+‖rawHessian v x‖) (closedBall (0 : Euclidean d) 1∩D) ∧
      (∫ x in closedBall (0 : Euclidean d) 1∩D,energyWeight v x+‖rawHessian v x‖)≤
        ε*(2+Real.log (1/ρ)/(-Real.log (S.maxRatio : ℝ)))+M := by
  obtain ⟨M,hM,hTerminal⟩ := actual_each_spatial_terminal_bad_loss d S hd hHom hB hHalf hInto ν
    hcap hE p hp hp1 hlower
  have hMass := actual_cylinder_mass_positive_of_adjacent_lower d S ν p hp hlower
  refine ⟨M,hM,?_⟩
  intro ε hε
  obtain ⟨C,hC,hAnn⟩ := actual_each_spatial_annular_bad_loss d S hd hHom hB hHalf hInto ν hcap hE p hp hp1 hlower ε hε
  refine ⟨C,hC,?_⟩
  intro ρ hρ hρ1
  dsimp only
  let v := normalizedHeatVacancy d S ν [] (ρ^2)
  let D : Set (Euclidean d) := {y | C*energyWeight v y<‖rawHessian v y‖}
  let f : Euclidean d → ℝ := fun x => energyWeight v x+‖rawHessian v x‖
  let A (w : List I) : Set (Euclidean d) := (S.wordMap w '' closedParentAnnulus d S)∩D
  let B (w : List I) : Set (Euclidean d) := (S.wordMap w '' closedBall (0 : Euclidean d) 1)∩D
  let a := aboveScaleFinset S ρ hρ
  let b := stoppedFinset S ρ hρ
  have hv : ContDiff ℝ 3 v := actual_normalized_heat_contDiff_three d S hd ν hcap hE [] (ρ^2) (sq_pos_of_pos hρ)
  have hvPos (x : Euclidean d) : 0<v x := actual_word_heat_positive d S hd hHom ν hcap hE []
    (hMass []) (ρ^2) (sq_pos_of_pos hρ) x
  have hN : Measurable (fun x => ‖gradient v x‖^2) := by
    have hg := arbitrary_gradient_measurable d v
    fun_prop
  have hW : Measurable (energyWeight v) := hN.div hv.continuous.measurable
  have hf : Measurable f := hW.add (arbitrary_rawHessian_norm_measurable d v)
  have hf0 (x : Euclidean d) : 0≤f x := add_nonneg (pointWeight_nonnegative _ _ (hvPos x)) (norm_nonneg _)
  have hD : MeasurableSet D := measurableSet_badHessian d v hv.continuous.measurable C
  have hA (w : List I) : MeasurableSet (A w) :=
    ((closedParentAnnulus_compact d S hHom).image (Dilation.lipschitzWith (f := S.wordMap w)).continuous).measurableSet.inter hD
  have hB (w : List I) : MeasurableSet (B w) :=
    ((isCompact_closedBall (0 : Euclidean d) 1).image (Dilation.lipschitzWith (f := S.wordMap w)).continuous).measurableSet.inter hD
  have hCover : closedBall (0 : Euclidean d) 1∩D⊆(⋃ w∈a,A w)∪(⋃ w∈b,B w) := by
    intro x hx
    rcases actual_closed_ball_annular_stopping_cover d S hρ hρ1 hx.1 with hxa|hxb
    · obtain ⟨w,hwx⟩ := mem_iUnion.mp hxa
      obtain ⟨hw,hxw⟩ := mem_iUnion.mp hwx
      exact Or.inl (mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨hw,⟨hxw,hx.2⟩⟩⟩)
    · obtain ⟨w,hwx⟩ := mem_iUnion.mp hxb
      obtain ⟨hw,hxw⟩ := mem_iUnion.mp hwx
      exact Or.inr (mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨hw,⟨hxw,hx.2⟩⟩⟩)
  have hiA (w : List I) (hw : w∈a) : IntegrableOn f (A w) :=
    (hAnn ρ hρ w ((mem_aboveScaleFinset S hρ w).mp hw)).1
  have hiB (w : List I) (hw : w∈b) : IntegrableOn f (B w) :=
    (hTerminal C hC ρ hρ w ((mem_stoppedFinset S hρ w).mp hw)).1
  obtain ⟨hi,hBudget⟩ := finite_two_cover_integral_le volume a b A B _
    (measurableSet_closedBall.inter hD) (fun w _ => hA w) (fun w _ => hB w) hCover f hf hf0 hiA hiB
  refine ⟨hi,?_⟩
  have hAB : (∑ w∈a,∫ x in A w,f x)+(∑ w∈b,∫ x in B w,f x)≤
      (∑ w∈a,(S.codedMeasure ν).real (S.attractorCylinder w)*ε)+
        (∑ w∈b,(S.codedMeasure ν).real (S.attractorCylinder w)*M) := by
    apply add_le_add
    · apply Finset.sum_le_sum
      intro w hw
      exact (hAnn ρ hρ w ((mem_aboveScaleFinset S hρ w).mp hw)).2
    · apply Finset.sum_le_sum
      intro w hw
      exact (hTerminal C hC ρ hρ w ((mem_stoppedFinset S hρ w).mp hw)).2
  have hASum := complete_ancestor_cylinder_mass_log_bound S ν hρ hρ1
  have hBSum := actual_stopped_cylinder_mass_eq_one S ν hρ hρ1
  have hEnd : (∑ w∈a,(S.codedMeasure ν).real (S.attractorCylinder w)*ε)+
      (∑ w∈b,(S.codedMeasure ν).real (S.attractorCylinder w)*M)≤
      ε*(2+Real.log (1/ρ)/(-Real.log (S.maxRatio : ℝ)))+M := by
    rw [←Finset.sum_mul,←Finset.sum_mul,hBSum,one_mul]
    exact add_le_add ((mul_le_mul_of_nonneg_right hASum hε.le).trans_eq (mul_comm _ _)) le_rfl
  exact hBudget.trans (hAB.trans hEnd)

end HarmonicMeasure.Annular
