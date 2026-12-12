module

public import ActualAnnularContactEndpoint
public import AnnularHeatTimes

@[expose] public section


/-! The literal finite physical good region used for the contact minorant.
Its Borel property and every contact/Hessian endpoint are proved on the
actual root heat function, with constants selected before the heat scale. -/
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

def actualAnnularGoodRegion (ν : Measure (ℕ→I)) (ρ : ℝ) (hρ : 0<ρ) (β : ℝ) :
    Set (Euclidean d) :=
  ⋃w∈aboveScaleFinset S ρ hρ,S.wordMap w ''
    (annularCore d S∩{y : Euclidean d | β≤‖gradient (normalizedHeatVacancy d S ν w (wordHeatTime S ρ w)) y‖})

theorem actualAnnularGoodRegion_measurable (hd : 3≤d)
    (hHom : ∀i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ)•y)
    (ν : Measure (ℕ→I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (ρ : ℝ) (hρ : 0<ρ) (β : ℝ) : MeasurableSet (actualAnnularGoodRegion d S ν ρ hρ β) := by
  classical
  unfold actualAnnularGoodRegion
  apply MeasurableSet.iUnion
  intro w
  apply MeasurableSet.iUnion
  intro hw
  let u := normalizedHeatVacancy d S ν w (wordHeatTime S ρ w)
  have ht : 0<wordHeatTime S ρ w := div_pos (sq_pos_of_pos hρ) (sq_pos_of_pos (actual_wordRatio_pos S w))
  have hu : ContDiff ℝ 2 u := (actual_normalized_heat_contDiff_three d S hd ν hcap hE w _ ht).of_le (by norm_num)
  have hG : ContDiff ℝ 1 (gradient u) := by
    change ContDiff ℝ 1 (fun y=>(InnerProductSpace.toDual ℝ (Euclidean d)).symm (fderiv ℝ u y))
    exact (InnerProductSpace.toDual ℝ (Euclidean d)).symm.contDiff.comp (hu.fderiv_right (by norm_num))
  exact (((annularCore_compact_subset d S hHom).1.inter_right
    (isClosed_le continuous_const hG.continuous.norm)).image (Dilation.lipschitzWith (f := S.wordMap w)).continuous).measurableSet

theorem actual_annular_good_region_contact_bounds (hd : 3≤d)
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
    ∃L x0 : ℝ,0≤L ∧ 0<x0 ∧ x0≤2 ∧ ∀ρ : ℝ,∀hρ : 0<ρ,
      MeasurableSet (actualAnnularGoodRegion d S ν ρ hρ β) ∧
      ∀x∈actualAnnularGoodRegion d S ν ρ hρ β,
        let v := normalizedHeatVacancy d S ν [] (ρ^2)
        gradient v x≠0 ∧ ‖rawHessian v x‖≤L*energyWeight v x ∧
        ‖rawHessian v x‖/energyWeight v x≤L ∧
        ∃r∈contactRadii d v x,r≤1 ∧ x0≤r*‖gradient v x‖/v x := by
  obtain ⟨L,x0,hL,hx0,hx02,hAll⟩ := actual_annular_uniform_contact_endpoint d S hd hHom hB hHalf
    hInto ν hcap hE p hp hp1 hlower β hβ
  refine ⟨L,x0,hL,hx0,hx02,?_⟩
  intro ρ hρ
  refine ⟨actualAnnularGoodRegion_measurable d S hd hHom ν hcap hE ρ hρ β,?_⟩
  intro x hx
  obtain ⟨w,hx⟩ := mem_iUnion.mp hx
  obtain ⟨hw,y,hy,rfl⟩ := mem_iUnion.mp hx
  have hh := hAll ρ hρ w ((mem_aboveScaleFinset S hρ w).mp hw) y hy.1 hy.2
  dsimp only at hh ⊢
  refine ⟨?_,hh.1,hh.2.1,hh.2.2⟩
  intro hzero
  obtain ⟨r,_hr,_hr1,hend⟩ := hh.2.2
  rw [hzero,norm_zero,mul_zero,zero_div] at hend
  exact (not_le_of_gt hx0) hend

end HarmonicMeasure.Annular
