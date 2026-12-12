module

public import SystemAnnularFloor
public import UniformGradientLoss
public import AnnularAllHeatBounds

@[expose] public section


/-! The manuscript's literal normalized annular small-gradient W+H loss,
uniform over all words and all0<eta<=1. Actual geometry, minimizing energy,
proved positivity and genuine C3 neighbourhood bounds discharge every
family/compactness/floor prerequisite. The prefix lower bound is explicit. -/
noncomputable section
open Filter Set MeasureTheory Metric
open HarmonicMeasure.SelfSimilar HarmonicMeasure.Contact HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology ContDiff
namespace HarmonicMeasure.Annular
open Potential
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096
variable {I : Type*} [Fintype I] [Nonempty I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]
variable (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))

theorem actual_annular_uniform_small_gradient_loss (hd : 3≤d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (hInto : ∀ i,S.maps i '' closedBall (0 : Euclidean d) 2⊆ball (0 : Euclidean d) 1)
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (p : ℝ) (hp : 0<p) (hp1 : p≤1)
    (hlower : ∀ i w,p*(S.codedMeasure ν).real (S.attractorCylinder w)≤
      (S.codedMeasure ν).real (S.attractorCylinder (i::w))) :
    ∀ ε : ℝ,0<ε → ∃ β : ℝ,0<β ∧ ∀ w : List I,∀ η : ℝ,0<η → η≤1 →
      let v := normalizedHeatVacancy d S ν w η
      IntegrableOn (fun x => ‖rawHessian v x‖+energyWeight v x)
        (annularCore d S∩{x : Euclidean d | ‖gradient v x‖<β}) ∧
      (∫ x in annularCore d S∩{x : Euclidean d | ‖gradient v x‖<β},
        ‖rawHessian v x‖+energyWeight v x)≤ε := by
  classical
  have hInto' : ∀ i,MapsTo (S.maps i) (closedBall (0 : Euclidean d) 1) (closedBall 0 1) := by
    intro i x hx
    exact ball_subset_closedBall (hInto i ⟨x,closedBall_subset_closedBall (by norm_num) hx,rfl⟩)
  obtain ⟨r,B,hr,hBpos,hBound⟩ := actual_annular_heat_uniform_local_C3 d S hd hHom hB hHalf hInto' ν hcap hE p hp hp1 hlower
  obtain ⟨a,ha,hFloor⟩ := actual_annular_uniform_heat_floor d S hd hHom hB hHalf hInto ν hcap hE
  have hMass := actual_cylinder_mass_positive_of_adjacent_lower d S ν p hp hlower
  have hPrefix (w : List I) : ν (symbolicCylinder w)≠0 :=
    actual_prefix_mass_ne_zero_of_real_pos d S ν w (hMass w)
  let J := List I × {η : ℝ // 0<η ∧ η≤1}
  let f : J → Euclidean d → ℝ := fun j => normalizedHeatVacancy d S ν j.1 j.2.val
  let U : Set (Euclidean d) := thickening (r/2) (annularCore d S)
  have hU : IsOpen U := isOpen_thickening
  have hK : IsCompact (annularCore d S) := (annularCore_compact_subset d S hHom).1
  have hKU : annularCore d S⊆U := self_subset_thickening (half_pos hr) _
  have hf (j : J) : ContDiffOn ℝ 3 (f j) U :=
    (actual_normalized_heat_contDiff_three d S hd ν hcap hE j.1 j.2.val j.2.property.1).contDiffOn
  have hAll (j : J) (x : Euclidean d) (hx : x∈U) (n : ℕ) (hn : n≤3) :
      ‖iteratedFDeriv ℝ n (f j) x‖≤B := hBound j.1 j.2.val j.2.property.1 j.2.property.2 x hx n hn
  have hLower (j : J) (x : Euclidean d) (hx : x∈annularCore d S) : a≤f j x :=
    hFloor j.1 (hPrefix j.1) j.2.val j.2.property.1 j.2.property.2 x hx
  intro ε hε
  obtain ⟨β,hβ,hLoss⟩ := uniform_smallGradientLoss_of_uniform_C3_and_floor d f U (annularCore d S)
    hU hK hKU hf B hBpos.le hAll a ha hLower ε hε
  exact ⟨β,hβ,fun w η hη hη1 => hLoss (w,⟨η,⟨hη,hη1⟩⟩)⟩

end HarmonicMeasure.Annular
