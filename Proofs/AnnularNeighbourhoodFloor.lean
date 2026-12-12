module

public import AnnularCompactLocalization
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section


/-! A true core floor extends to one fixed neighbourhood, uniformly in words,
by the actually constructed smooth compact C3 localizations and the MVT. -/
noncomputable section
open Filter Set MeasureTheory Metric
open HarmonicMeasure.SelfSimilar
open scoped ENNReal NNReal Topology ContDiff
namespace HarmonicMeasure.Annular
open Potential
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096
variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]
variable (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))

theorem actual_annular_neighbourhood_floor_of_core_floor (hd : 3≤d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (a : ℝ) (ha : 0<a)
    (hFloor : ∀ w : List I,ν (symbolicCylinder w)≠0 → ∀ x∈annularCore d S,
      a≤normalizedCylinderVacancy d S ν w x) :
    ∃ r : ℝ,0<r ∧ ∀ w : List I,ν (symbolicCylinder w)≠0 →
      ∀ x∈annularCore d S,∀ y : Euclidean d,‖x-y‖<r →
        a/2≤normalizedCylinderVacancy d S ν w y := by
  obtain ⟨χ,_hχ,_hRange,_hCχ,r,hr,hPlateau,M,hM,hLocal⟩ :=
    actual_annular_common_localization d S hd hHom hB hHalf ν hcap hE
  let r₀ : ℝ := min r (a/(2*(M+1)))
  have hr₀ : 0<r₀ := lt_min hr (by positivity)
  refine ⟨r₀,hr₀,?_⟩
  intro w hw x hx y hxy
  obtain ⟨hL,_hcL,hBound⟩ := hLocal w hw
  let L : Euclidean d → ℝ := localizedVacancy d S ν χ w
  have hLip : ‖L y-L x‖≤M*‖y-x‖ := by
    apply (convex_univ : Convex ℝ (univ : Set (Euclidean d))).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hL.differentiable (by simp) z) (fun z _ => ?_) (mem_univ x) (mem_univ y)
    rw [←norm_iteratedFDeriv_one]
    exact hBound z 1 (by omega)
  have hxyR : ‖x-y‖<r := hxy.trans_le (min_le_left _ _)
  have hLx : L x=normalizedCylinderVacancy d S ν w x := by
    dsimp only [L,localizedVacancy]
    rw [hPlateau x hx x (by simpa only [sub_self,norm_zero] using hr),one_mul]
  have hLy : L y=normalizedCylinderVacancy d S ν w y := by
    dsimp only [L,localizedVacancy]
    rw [hPlateau x hx y hxyR,one_mul]
  rw [hLx,hLy,Real.norm_eq_abs,norm_sub_rev] at hLip
  have hDist : ‖x-y‖*(2*(M+1))<a :=
    (lt_div_iff₀ (by positivity : 0<2*(M+1))).mp (hxy.trans_le (min_le_right _ _))
  have hLower := hFloor w hw x hx
  have hAbs := neg_le_abs (normalizedCylinderVacancy d S ν w y-normalizedCylinderVacancy d S ν w x)
  nlinarith [norm_nonneg (x-y)]

end HarmonicMeasure.Annular
