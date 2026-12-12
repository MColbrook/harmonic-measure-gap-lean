module

public import AnnularZeroHeatLimit
public import LocalHeatBounds

@[expose] public section


/-! Genuine uniform local C3 estimates for every word and every heat time
in (0,1], including a common open neighbourhood of the literal annular core.
The same actual hypotheses as the manuscript normalization are used. -/
noncomputable section
open Filter Set MeasureTheory Metric
open HarmonicMeasure.SelfSimilar
open scoped ENNReal NNReal Topology ContDiff Laplacian BoundedContinuousFunction
namespace HarmonicMeasure.Annular
open Potential
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096
variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]
variable (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))

theorem actual_annular_heat_uniform_local_C3 (hd : 3≤d)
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
    ∃ r B : ℝ,0<r ∧ 0<B ∧ ∀ w : List I,∀ η : ℝ,0<η → η≤1 →
      ∀ x∈thickening (r/2) (annularCore d S),∀ n : ℕ,n≤3 →
        ‖iteratedFDeriv ℝ n (normalizedHeatVacancy d S ν w η) x‖≤B := by
  obtain ⟨P,C,hC,hBound⟩ := actual_Uw_common_norm_polynomial_bound d S hd hHom hB hHalf hInto ν
    hcap hE p hp hp1 hlower
  obtain ⟨χ,hχ,hχBounds,hχComp,r,hr,hPlateau,M,hM,hLocal⟩ :=
    actual_annular_common_localization d S hd hHom hB hHalf ν hcap hE
  have hMass := actual_cylinder_mass_positive_of_adjacent_lower d S ν p hp hlower
  have hPrefix (w : List I) : ν (symbolicCylinder w)≠0 :=
    actual_prefix_mass_ne_zero_of_real_pos d S ν w (hMass w)
  obtain ⟨B,hBpos,hAll⟩ := local_heat_uniform_C3_bound d P C M (1+r) (r/2)
    hC.le hM.le (by linarith) (half_pos hr)
  refine ⟨r,B,hr,hBpos,?_⟩
  intro w η hη hη1 x hx n hn
  obtain ⟨a,ha,hxa⟩ := mem_thickening_iff.mp hx
  have haNorm : ‖a‖≤1 := by
    simpa only [mem_closedBall,dist_zero_right] using (annularCore_compact_subset d S hHom).2.2 ha
  have hxaNorm : ‖x-a‖<r/2 := by simpa only [dist_eq_norm] using hxa
  have hxNorm : ‖x‖≤1+r := by
    have h := norm_le_norm_sub_add x a
    linarith
  obtain ⟨hL,hLComp,hLBound⟩ := hLocal w (hPrefix w)
  apply hAll (normalizedCylinderVacancy d S ν w) (localizedVacancy d S ν χ w)
    (normalizedCylinderVacancy_measurable d S ν w) (hBound w) hL hLComp hLBound η hη hη1 x hxNorm _ n hn
  intro y hy
  have hay : ‖a-y‖<r := by
    calc
      ‖a-y‖≤‖a-x‖+‖x-y‖ := norm_sub_le_norm_sub_add_norm_sub a x y
      _<r/2+r/2 := add_lt_add (by simpa only [norm_sub_rev] using hxaNorm) hy
      _=r := add_halves r
  unfold localizedVacancy
  rw [hPlateau a ha y hay,one_mul]

end HarmonicMeasure.Annular
