module

public import FullGoodRegionTrim
public import AnnularBoundaryNull

@[expose] public section


/-!
The annular estimates on the open annuli of Lemma 4.3. Sphere boundaries and their images under word maps have measure zero, giving the same trimming integral as the corresponding closed annuli.
-/
noncomputable section
open Filter Set MeasureTheory Metric
open HarmonicMeasure.SelfSimilar HarmonicMeasure.Reduction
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

theorem dilation_image_unitSphere_volume_zero (f : Euclidean d →ᵈ Euclidean d) :
    volume (f '' sphere (0 : Euclidean d) 1) = 0 := by
  have hsub : f '' sphere (0 : Euclidean d) 1 ⊆ sphere (f 0) (Dilation.ratio f : ℝ) := by
    rintro x ⟨y,hy,rfl⟩
    rw [mem_sphere,Dilation.dist_eq]
    rw [mem_sphere] at hy
    rw [hy,mul_one]
  exact measure_mono_null hsub (Measure.addHaar_sphere volume _ _)

theorem closedParentAnnulus_sdiff_parent_subset_boundary :
    closedParentAnnulus d S \ parentAnnulus d S ⊆ sphere (0 : Euclidean d) 1 ∪
      ⋃ i : I,S.maps i '' sphere (0 : Euclidean d) 1 := by
  intro x hx
  by_cases hb : x∈ball (0 : Euclidean d) 1
  · have hi : x∈⋃ i : I,S.maps i '' closedBall (0 : Euclidean d) 1 := by
      by_contra hn
      exact hx.2 (show x∈parentAnnulus d S from ⟨hb,hn⟩)
    obtain ⟨i,y,hy,hyx⟩ := mem_iUnion.mp hi
    have hyn : y∉ball (0 : Euclidean d) 1 := by
      intro hyB
      exact hx.1.2 (mem_iUnion.mpr ⟨i,y,hyB,hyx⟩)
    have hyS : y∈sphere (0 : Euclidean d) 1 := by
      rw [mem_sphere]
      apply le_antisymm hy
      exact le_of_not_gt hyn
    exact Or.inr (mem_iUnion.mpr ⟨i,y,hyS,hyx⟩)
  · apply Or.inl
    rw [mem_sphere]
    exact le_antisymm hx.1.1 (le_of_not_gt hb)

theorem parentAnnulus_ae_eq_core
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y) :
    parentAnnulus d S =ᵐ[volume] annularCore d S := by
  have hNull : volume (closedParentAnnulus d S \ parentAnnulus d S) = 0 := by
    apply measure_mono_null (closedParentAnnulus_sdiff_parent_subset_boundary d S)
    apply measure_union_null (Measure.addHaar_sphere volume _ _)
    apply measure_iUnion_null
    intro i
    exact dilation_image_unitSphere_volume_zero d (S.maps i)
  have hParent : closedParentAnnulus d S =ᵐ[volume] parentAnnulus d S := by
    apply ae_eq_set.mpr
    refine ⟨hNull,?_⟩
    rw [sdiff_eq_empty.mpr (parentAnnulus_subset_closedParentAnnulus d S),measure_empty]
  exact hParent.symm.trans (closedParentAnnulus_ae_eq_core d S hHom)

theorem word_image_core_sdiff_parent_volume_zero
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (w : List I) : volume (S.wordMap w '' (annularCore d S \ parentAnnulus d S)) = 0 := by
  have hsub : annularCore d S \ parentAnnulus d S ⊆ sphere (0 : Euclidean d) 1 ∪
      ⋃ i : I,S.maps i '' sphere (0 : Euclidean d) 1 := by
    intro x hx
    exact closedParentAnnulus_sdiff_parent_subset_boundary d S
      ⟨(annularCore_compact_subset d S hHom).2.1 hx.1,hx.2⟩
  apply measure_mono_null (image_mono hsub)
  rw [Set.image_union,Set.image_iUnion]
  apply measure_union_null (image_sphere_volume_zero d S w)
  apply measure_iUnion_null
  intro i
  rw [Set.image_image]
  simpa only [Dilation.coe_comp,Function.comp_def] using
    dilation_image_unitSphere_volume_zero d ((S.wordMap w).comp (S.maps i))

/-- The good region with the EXACT open annulus A of the manuscript. -/
def paperAnnularGoodRegion (ν : Measure (ℕ→I)) (ρ : ℝ) (hρ : 0 < ρ) (β : ℝ) :
    Set (Euclidean d) :=
  ⋃ w∈aboveScaleFinset S ρ hρ,S.wordMap w ''
    (parentAnnulus d S∩{y : Euclidean d | β≤‖gradient
      (normalizedHeatVacancy d S ν w (wordHeatTime S ρ w)) y‖})

theorem actualAnnularGoodRegion_ae_eq_paper
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (ν : Measure (ℕ→I)) (ρ : ℝ) (hρ : 0 < ρ) (β : ℝ) :
    actualAnnularGoodRegion d S ν ρ hρ β =ᵐ[volume] paperAnnularGoodRegion d S ν ρ hρ β := by
  have hSubset : paperAnnularGoodRegion d S ν ρ hρ β ⊆ actualAnnularGoodRegion d S ν ρ hρ β := by
    intro x hx
    obtain ⟨w,hx⟩ := mem_iUnion.mp hx
    obtain ⟨hw,y,hy,rfl⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨hw,y,⟨subset_closure hy.1,hy.2⟩,rfl⟩⟩
  have hDiff : actualAnnularGoodRegion d S ν ρ hρ β \ paperAnnularGoodRegion d S ν ρ hρ β ⊆
      ⋃ w : List I,S.wordMap w '' (annularCore d S \ parentAnnulus d S) := by
    intro x hx
    obtain ⟨w,hxw⟩ := mem_iUnion.mp hx.1
    obtain ⟨hw,y,hy,hyx⟩ := mem_iUnion.mp hxw
    have hyNot : y∉parentAnnulus d S := by
      intro hyP
      exact hx.2 (mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨hw,y,⟨hyP,hy.2⟩,hyx⟩⟩)
    exact mem_iUnion.mpr ⟨w,y,⟨hy.1,hyNot⟩,hyx⟩
  apply ae_eq_set.mpr
  refine ⟨measure_mono_null hDiff (measure_iUnion_null fun w =>
    word_image_core_sdiff_parent_volume_zero d S hHom w),?_⟩
  rw [sdiff_eq_empty.mpr hSubset,measure_empty]

/-- The literal source energy ratio using its open-annulus good set. -/
def paperGoodComplEnergyRatio (ν : Measure (ℕ→I)) (ψ : Euclidean d→ℝ) (β ρ : ℝ) : ℝ :=
  if hρ : 0 < ρ then
    (∫ x in (paperAnnularGoodRegion d S ν ρ hρ β)ᶜ,
      ψ x*(energyWeight (normalizedHeatVacancy d S ν [] (ρ^2)) x+
        ‖rawHessian (normalizedHeatVacancy d S ν [] (ρ^2)) x‖))/Heat.logScale ρ
  else 0

theorem paperGoodComplEnergyRatio_eq_actual
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (ν : Measure (ℕ→I)) (ψ : Euclidean d→ℝ) (β ρ : ℝ) :
    paperGoodComplEnergyRatio d S ν ψ β ρ = actualGoodComplEnergyRatio d S ν ψ β ρ := by
  by_cases hρ : 0 < ρ
  · simp only [paperGoodComplEnergyRatio,actualGoodComplEnergyRatio,dif_pos hρ]
    apply congrArg (fun z : ℝ => z/Heat.logScale ρ)
    apply setIntegral_congr_set
    filter_upwards [(actualAnnularGoodRegion_ae_eq_paper d S hHom ν ρ hρ β).symm] with x hx
    exact congrArg Not hx
  · simp only [paperGoodComplEnergyRatio,actualGoodComplEnergyRatio,dif_neg hρ]

theorem paper_good_compl_energy_iterated_limsup (hd : 3≤d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (hInto : ∀ i,S.maps i '' closedBall (0 : Euclidean d) 2⊆ball (0 : Euclidean d) 1)
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (p : ℝ) (hp : 0<p) (hp1 : p≤1)
    (hlower : ∀ i w,p*(S.codedMeasure ν).real (S.attractorCylinder w)≤
      (S.codedMeasure ν).real (S.attractorCylinder (i::w)))
    (ψ : Euclidean d → ℝ) (hψ : Measurable ψ)
    (hψBounds : ∀ x,0≤ψ x ∧ ψ x≤1) (hcψ : HasCompactSupport ψ) :
    Tendsto (fun β : ℝ => limsup (fun ρ : ℝ => paperGoodComplEnergyRatio d S ν ψ β ρ)
      (𝓝[>] (0 : ℝ))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simpa only [paperGoodComplEnergyRatio_eq_actual d S hHom] using
    actual_good_compl_energy_iterated_limsup d S hd hHom hB hHalf hInto ν hcap hE p hp hp1
      hlower ψ hψ hψBounds hcψ

end HarmonicMeasure.Annular
