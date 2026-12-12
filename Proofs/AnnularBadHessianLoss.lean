module

public import AnnularAllHeatBounds
public import AnnularHeatAffine
public import BadHessianDomain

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

theorem actual_annular_uniform_bad_hessian_loss (hd : 3≤d)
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
    ∀ ε : ℝ,0<ε → ∃ C : ℝ,1≤C ∧ ∀ w : List I,∀ η : ℝ,0<η → η≤1 →
      let v := normalizedHeatVacancy d S ν w η
      IntegrableOn (fun x => energyWeight v x+‖rawHessian v x‖)
        (annularCore d S∩{y | C*energyWeight v y<‖rawHessian v y‖}) ∧
      (∫ x in annularCore d S∩{y | C*energyWeight v y<‖rawHessian v y‖},
        energyWeight v x+‖rawHessian v x‖)≤ε := by
  obtain ⟨r,B,hr,hBpos,hAll⟩ := actual_annular_heat_uniform_local_C3 d S hd hHom hB hHalf hInto ν
    hcap hE p hp hp1 hlower
  let U : Set (Euclidean d) := thickening (r/2) (annularCore d S)
  have hU : IsOpen U := isOpen_thickening
  have hKU : annularCore d S⊆U := self_subset_thickening (half_pos hr) _
  let F (q : List I × Ioc (0 : ℝ) 1) := normalizedHeatVacancy d S ν q.1 q.2
  have hF (q : List I × Ioc (0 : ℝ) 1) : ContDiff ℝ 3 (F q) :=
    actual_normalized_heat_contDiff_three d S hd ν hcap hE q.1 q.2 q.2.property.1
  have hMass := actual_cylinder_mass_positive_of_adjacent_lower d S ν p hp hlower
  intro ε hε
  obtain ⟨C,hC,hLoss⟩ := uniform_badHessian_literal_of_uniform_C3 d F U (annularCore d S)
    hU (annularCore_compact_subset d S hHom).1 hKU
    (fun q => (hF q).contDiffOn) (fun q => (hF q).continuous.measurable)
    (fun q x _ => actual_word_heat_positive d S hd hHom ν hcap hE q.1 (hMass q.1)
      q.2 q.2.property.1 x) B hBpos.le
    (fun q x hx n hn => hAll q.1 q.2 q.2.property.1 q.2.property.2 x hx n hn) ε hε
  refine ⟨C,hC,?_⟩
  intro w η hη hη1
  exact hLoss (w,⟨η,hη,hη1⟩)

end HarmonicMeasure.Annular
