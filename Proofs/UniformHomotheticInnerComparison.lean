module

public import UniformHomotheticKilledDomination
public import BrownianSphereMeanIntegral
public import BrownianScaledHarnack

@[expose] public section


/-! Genuine coarse comparison of all Borel landing targets on the inner
sphere of every isolated homothetic copy. Uniform killed/full comparison,
ordinary sphere means, and actual equilibrium normalization discharge all
analytic inputs. This is a coarse comparison, not the near-one error rate.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ENNReal NNReal Classical

namespace HarmonicMeasure.Potential

def homotheticEquilibriumProbability (d : ℕ) (hd : 3≤d)
    (K : Set (Euclidean d)) (hK : IsCompact K) (hcap : newtonianCapacityOn d K≠0)
    (c : Euclidean d) (r : NNReal) (hr : r≠0) : ProbabilityMeasure (Euclidean d) :=
  (canonicalEquilibriumProbability d hd K hK hcap).map (positiveHomothety d c r hr)

theorem homotheticEquilibriumProbability_eq_canonical (d : ℕ) (hd : 3≤d)
    (K : Set (Euclidean d)) (hK : IsCompact K) (hcap : newtonianCapacityOn d K≠0)
    (c : Euclidean d) (r : NNReal) (hr : r≠0) :
    homotheticEquilibriumProbability d hd K hK hcap c r hr=
      canonicalEquilibriumProbability d hd ((positiveHomothety d c r hr) '' K)
        (hK.image (positiveHomothety d c r hr).continuous)
        (by rw [newtonianCapacityOn_image_positiveHomothety d c r hr K]
            exact mul_ne_zero (pow_ne_zero _ (ENNReal.coe_ne_zero.mpr hr)) hcap) :=
  canonicalEquilibriumProbability_map_homeomorph_scaled d hd _ r hr
    (positiveHomothety_edist d c r hr) K hK hcap

theorem homotheticEquilibriumProbability_carried (d : ℕ) (hd : 3≤d)
    (K : Set (Euclidean d)) (hK : IsCompact K) (hcap : newtonianCapacityOn d K≠0)
    (c : Euclidean d) (r : NNReal) (hr : r≠0) :
    (homotheticEquilibriumProbability d hd K hK hcap c r hr : Measure (Euclidean d))
      ((positiveHomothety d c r hr) '' K)ᶜ=0 := by
  rw [homotheticEquilibriumProbability_eq_canonical]
  exact canonicalEquilibriumProbability_carried d hd _ _ _

end HarmonicMeasure.Potential
namespace HarmonicMeasure.Heat

theorem exists_uniform_homothetic_inner_comparison (d : ℕ) (hd : 3≤d)
    (K : Set (Ambient d)) (hK : IsCompact K)
    (hHalf : K⊆closedBall (0 : Ambient d) (1/2)) (hcap : newtonianCapacityOn d K≠0) :
    ∃ Q : ℝ,1≤Q ∧ ∀ (c : Ambient d) (r : NNReal) (hr : r≠0),
      let L := (positiveHomothety d c r hr) '' K
      ∀ (E : Set (Ambient d)) (hE : IsCompact E),L⊆E → E∩ball c (2*(r : ℝ))⊆L →
      ∀ (A : Set (Ambient d)), MeasurableSet A → A⊆L → ∀ x∈sphere c (r : ℝ),
        hittingProbability d Eᶜ hE.isClosed.isOpen_compl A x ≤
          Q*(homotheticEquilibriumProbability d hd K hK hcap c r hr : Measure (Ambient d)).real A*
            hittingProbability d Eᶜ hE.isClosed.isOpen_compl L x ∧
        (homotheticEquilibriumProbability d hd K hK hcap c r hr : Measure (Ambient d)).real A*
            hittingProbability d Eᶜ hE.isClosed.isOpen_compl L x ≤
          Q*hittingProbability d Eᶜ hE.isClosed.isOpen_compl A x := by
  obtain ⟨B,hB,hDom⟩ := exists_uniform_homothetic_killed_domination d hd K hK hHalf hcap
  obtain ⟨C,hC,hCmp⟩ := exists_hittingProbability_scaledSphere_comparison_constant d hd
  let T := B*C
  have hT : 1≤T := by
    dsimp [T]
    nlinarith [mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr hC)]
  refine ⟨T^2,by nlinarith,?_⟩
  intro c r hr
  dsimp only
  let e := positiveHomothety d c r hr
  let L := e '' K
  have hL : IsCompact L := hK.image e.continuous
  have hcapL : newtonianCapacityOn d L≠0 := by
    rw [newtonianCapacityOn_image_positiveHomothety d c r hr K]
    exact mul_ne_zero (pow_ne_zero _ (ENNReal.coe_ne_zero.mpr hr)) hcap
  let π := homotheticEquilibriumProbability d hd K hK hcap c r hr
  have hπeq : π=canonicalEquilibriumProbability d hd L hL hcapL :=
    homotheticEquilibriumProbability_eq_canonical d hd K hK hcap c r hr
  have hπL : (π : Measure (Ambient d)).real L=1 := by
    have hs := homotheticEquilibriumProbability_carried d hd K hK hcap c r hr
    have hh := measure_add_measure_compl (μ := (π : Measure (Ambient d))) hL.isClosed.measurableSet
    rw [hs,add_zero,measure_univ] at hh
    change ((π : Measure (Ambient d)) L).toReal=1
    rw [hh]
    rfl
  have hrp : 0<(r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)
  have hHalfL : L⊆closedBall c ((r : ℝ)/2) := by
    rintro z ⟨y,hy,rfl⟩
    apply mem_closedBall.mpr
    rw [dist_eq_norm,positiveHomothety_apply,show c+(r : ℝ)•y-c=(r : ℝ)•y by abel,
      norm_smul,Real.norm_of_nonneg r.coe_nonneg]
    have hn := mem_closedBall_zero_iff.mp (hHalf hy)
    nlinarith
  let V := ball c (2*(r : ℝ))
  let D := V∩Lᶜ
  have hD : IsOpen D := isOpen_ball.inter hL.isClosed.isOpen_compl
  let θ := translatedUniformSphereMeasure d (by omega) c r
  have hθ : θ.real univ=1 := by
    change (θ univ).toReal=1
    rw [measure_univ]
    rfl
  have hθsphere : θ (sphere c (r : ℝ))ᶜ=0 := translatedUniformSphereMeasure_carried d (by omega) c hrp
  have hAnn : {z : Ambient d | (r : ℝ)/2<dist z c ∧ dist z c<2*(r : ℝ)}⊆D := by
    intro z hz
    exact ⟨mem_ball.mpr hz.2,fun h => not_le_of_gt hz.1 (mem_closedBall.mp (hHalfL h))⟩
  have hLball : L⊆ball c (r : ℝ) := fun z hz => mem_ball.mpr (by
    have hn := mem_closedBall.mp (hHalfL hz)
    linarith)
  let S := (newtonianSphereLevel d r*newtonianCapacityOn d L).toReal
  have hMean (A : Set (Ambient d)) (hA : MeasurableSet A) :
      (∫ y,hittingProbability d Lᶜ hL.isClosed.isOpen_compl A y ∂θ)=
        S*(π : Measure (Ambient d)).real A := by
    rw [integral_hittingProbability_eq_capacity_probability d hd L hL hcapL c hrp hLball A hA,←hπeq]
  intro E hE hLE hLocal
  have hDomE (A : Set (Ambient d)) (hA : MeasurableSet A) (hAL : A⊆L)
      (x : Ambient d) (hx : x∈sphere c (r : ℝ)) := hDom c r hr E hE hLE hLocal A hA hAL x hx
  have hDomL (A : Set (Ambient d)) (hA : MeasurableSet A) (hAL : A⊆L)
      (x : Ambient d) (hx : x∈sphere c (r : ℝ)) := hDom c r hr L hL (subset_refl _) inter_subset_left A hA hAL x hx
  have hBounds (A : Set (Ambient d)) (hA : MeasurableSet A) (hAL : A⊆L)
      (x : Ambient d) (hx : x∈sphere c (r : ℝ)) :
      hittingProbability d Eᶜ hE.isClosed.isOpen_compl A x≤T*(S*(π : Measure (Ambient d)).real A) ∧
        S*(π : Measure (Ambient d)).real A≤T*hittingProbability d Eᶜ hE.isClosed.isOpen_compl A x := by
    have hPoint := integral_comparison_of_uniform_comparison θ (sphere c (r : ℝ)) hθsphere
      (hittingProbability d Lᶜ hL.isClosed.isOpen_compl A)
      (hittingProbability_integrable d Lᶜ hL.isClosed.isOpen_compl A hA θ) C
      (hCmp c r hrp Lᶜ hL.isClosed.isOpen_compl (fun z hz => (hAnn hz).2) A hA) x hx
    rw [hMean A hA] at hPoint
    constructor
    · calc
        _ ≤ B*hittingProbability d D hD A x := (hDomE A hA hAL x hx).2
        _ ≤ B*hittingProbability d Lᶜ hL.isClosed.isOpen_compl A x :=
          mul_le_mul_of_nonneg_left (hDomL A hA hAL x hx).1 (by linarith)
        _ ≤ B*(C*(S*(π : Measure (Ambient d)).real A)) :=
          mul_le_mul_of_nonneg_left hPoint.2 (by linarith)
        _ = _ := by dsimp [T];ring
    · have hBound (z : Ambient d) (hz : z∈sphere c (r : ℝ)) :
          hittingProbability d Lᶜ hL.isClosed.isOpen_compl A z≤
            T*hittingProbability d Eᶜ hE.isClosed.isOpen_compl A x := by
        calc
          _ ≤ B*hittingProbability d D hD A z := (hDomL A hA hAL z hz).2
          _ ≤ B*(C*hittingProbability d D hD A x) := mul_le_mul_of_nonneg_left
            (hCmp c r hrp D hD hAnn A hA z hz x hx) (by linarith)
          _ ≤ B*(C*hittingProbability d Eᶜ hE.isClosed.isOpen_compl A x) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hDomE A hA hAL x hx).1
              (by linarith)) (by linarith)
          _ = _ := by dsimp [T];ring
      have hI := integral_mono_ae (hittingProbability_integrable d Lᶜ hL.isClosed.isOpen_compl A hA θ)
        (integrable_const (T*hittingProbability d Eᶜ hE.isClosed.isOpen_compl A x)) (by
          filter_upwards [show ∀ᵐ z ∂θ,z∈sphere c (r : ℝ) from ae_iff.mpr hθsphere] with z hz
          exact hBound z hz)
      rw [hMean A hA] at hI
      simpa only [integral_const,hθ,one_smul] using hI
  intro A hA hAL x hx
  have hAmean := hBounds A hA hAL x hx
  have hKmean := hBounds L hL.isClosed.measurableSet (subset_refl _) x hx
  rw [hπL,mul_one] at hKmean
  have hp : 0≤(π : Measure (Ambient d)).real A := ENNReal.toReal_nonneg
  have hT0 : 0≤T := by linarith
  constructor
  · have hm := mul_le_mul_of_nonneg_left hKmean.2 (mul_nonneg hT0 hp)
    nlinarith only [hAmean.1,hm]
  · have hm1 := mul_le_mul_of_nonneg_left hKmean.1 hp
    have hm2 := mul_le_mul_of_nonneg_left hAmean.2 hT0
    nlinarith only [hm1,hm2]

end HarmonicMeasure.Heat
