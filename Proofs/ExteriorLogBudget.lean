module

public import AnnularLogBudget
public import RootExteriorHeat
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

theorem actual_bounded_ball_bad_loss_log_budget (hd : 3≤d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (hInto : ∀ i,MapsTo (S.maps i) (closedBall (0 : Euclidean d) 1) (closedBall 0 1))
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (p : ℝ) (hp : 0<p) (hp1 : p≤1)
    (hlower : ∀ i w,p*(S.codedMeasure ν).real (S.attractorCylinder w)≤
      (S.codedMeasure ν).real (S.attractorCylinder (i::w))) (R : ℝ) (hR : 1≤R) :
    ∃ M : ℝ,0≤M ∧ ∀ ε : ℝ,0<ε → ∃ C : ℝ,1≤C ∧ ∀ ρ : ℝ,0<ρ → ρ<1 →
      let v := normalizedHeatVacancy d S ν [] (ρ^2)
      let D := {y : Euclidean d | C*energyWeight v y<‖rawHessian v y‖}
      IntegrableOn (fun x => energyWeight v x+‖rawHessian v x‖) (closedBall (0 : Euclidean d) R∩D) ∧
      (∫ x in closedBall (0 : Euclidean d) R∩D,energyWeight v x+‖rawHessian v x‖)≤
        ε*(2+Real.log (1/ρ)/(-Real.log (S.maxRatio : ℝ)))+M := by
  obtain ⟨M,hM,hUnit⟩ := actual_unit_ball_bad_loss_log_budget d S hd hHom hB hHalf hInto ν
    hcap hE p hp hp1 hlower
  obtain ⟨B,hBpos,hExterior⟩ := actual_root_heat_exterior_uniform_C3 d S hd hHalf ν hcap hE R hR
  let E : Set (Euclidean d) := closedBall 0 R\ball 0 1
  have hECompact : IsCompact E := (isCompact_closedBall (0 : Euclidean d) R).inter_right isOpen_ball.isClosed_compl
  let M₀ : ℝ := M+2*B*volume.real E
  have hMass := actual_cylinder_mass_positive_of_adjacent_lower d S ν p hp hlower
  refine ⟨M₀,by dsimp only [M₀];positivity,?_⟩
  intro ε hε
  obtain ⟨C,hC,hInside⟩ := hUnit ε hε
  refine ⟨C,hC,?_⟩
  intro ρ hρ hρ1
  dsimp only
  let v := normalizedHeatVacancy d S ν [] (ρ^2)
  let D : Set (Euclidean d) := {y | C*energyWeight v y<‖rawHessian v y‖}
  let f : Euclidean d → ℝ := fun x => energyWeight v x+‖rawHessian v x‖
  have hv : ContDiff ℝ 3 v := actual_normalized_heat_contDiff_three d S hd ν hcap hE [] (ρ^2) (sq_pos_of_pos hρ)
  have hvPos (x : Euclidean d) : 0<v x := actual_word_heat_positive d S hd hHom ν hcap hE []
    (hMass []) (ρ^2) (sq_pos_of_pos hρ) x
  have hHB (x : Euclidean d) (hx : x∈E) : ‖rawHessian v x‖≤B := by
    rw [rawHessian_norm_eq_nested d v x (hv.contDiffAt.of_le (by norm_num))]
    apply (nested_derivative_norms_le_of_iterated v x B _).2.2.1
    intro n hn
    have hxLo : 1≤‖x‖ := le_of_not_gt (by simpa only [mem_ball,dist_zero_right] using hx.2)
    have hxHi : ‖x‖≤R := by simpa only [mem_closedBall,dist_zero_right] using hx.1
    exact hExterior (ρ^2) (sq_pos_of_pos hρ) (by nlinarith) x hxLo hxHi n hn
  have hEx := badHessian_literal_integral_le_uniform d v hv.continuous.measurable E hECompact
    (fun x _ => hvPos x) B hBpos.le hHB C hC
  have hIn := hInside ρ hρ hρ1
  have hD : MeasurableSet D := measurableSet_badHessian d v hv.continuous.measurable C
  have hGrad := arbitrary_gradient_measurable d v
  have hN : Measurable (fun x => ‖gradient v x‖^2) := by fun_prop
  have hf : Measurable f := (hN.div hv.continuous.measurable).add (arbitrary_rawHessian_norm_measurable d v)
  have hf0 (x : Euclidean d) : 0≤f x := add_nonneg (pointWeight_nonnegative _ _ (hvPos x)) (norm_nonneg _)
  have hCover : closedBall (0 : Euclidean d) R∩D⊆
      (closedBall (0 : Euclidean d) 1∩D)∪(E∩D) := by
    intro x hx
    by_cases hx1 : x∈closedBall (0 : Euclidean d) 1
    · exact Or.inl ⟨hx1,hx.2⟩
    · exact Or.inr ⟨⟨hx.1,fun hb => hx1 (ball_subset_closedBall hb)⟩,hx.2⟩
  have hCombined := finite_two_cover_integral_le volume (Finset.univ : Finset Unit) (Finset.univ : Finset Unit)
    (fun _ => closedBall (0 : Euclidean d) 1∩D) (fun _ => E∩D) (closedBall (0 : Euclidean d) R∩D)
    (measurableSet_closedBall.inter hD) (fun _ _ => measurableSet_closedBall.inter hD)
    (fun _ _ => hECompact.measurableSet.inter hD) (by
      intro x hx
      rcases hCover hx with ha|hb
      · exact Or.inl (mem_iUnion.mpr ⟨(),mem_iUnion.mpr ⟨Finset.mem_univ (),ha⟩⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨(),mem_iUnion.mpr ⟨Finset.mem_univ (),hb⟩⟩)) f hf hf0
    (fun _ _ => hIn.1) (fun _ _ => hEx.1)
  have hBudget : (∫ x in closedBall (0 : Euclidean d) R∩D,f x)≤
      (∫ x in closedBall (0 : Euclidean d) 1∩D,f x)+(∫ x in E∩D,f x) := by simpa using hCombined.2
  refine ⟨hCombined.1,?_⟩
  have hUpper := hBudget.trans (add_le_add hIn.2 hEx.2)
  dsimp only [M₀]
  linarith

end HarmonicMeasure.Annular
