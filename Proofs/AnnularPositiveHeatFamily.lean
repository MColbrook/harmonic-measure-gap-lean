module

public import AnnularPositiveHeatCore
public import PolynomialHeatCompactness

@[expose] public section


/-! Actual word-normalized heat families on closed strictly positive time
intervals have common C3 bounds and compact C2 jets on every compact set.
The manuscript's genuine adjacent-cylinder lower bound remains explicit;
zero-time gluing and positivity of all cluster functions are separate. -/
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

theorem actual_Uw_common_norm_polynomial_bound (hd : 3≤d)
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
    ∃ P : ℕ,∃ C : ℝ,0<C ∧ ∀ w y,‖normalizedCylinderVacancy d S ν w y‖≤C*(1+‖y‖)^P := by
  obtain ⟨P,C,hC,hbound⟩ := actual_Uw_common_polynomial_bound d S hd hHom hB hHalf hInto ν
    hcap hE p hp hp1 hlower
  refine ⟨P,C,hC,?_⟩
  intro w y
  rw [Real.norm_eq_abs,abs_of_nonneg (normalizedCylinderVacancy_nonnegative d S hd ν hcap hE w y)]
  exact hbound w y

theorem actual_normalized_heat_uniform_C3_bound (hd : 3≤d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (hInto : ∀ i,MapsTo (S.maps i) (closedBall (0 : Euclidean d) 1) (closedBall 0 1))
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (p : ℝ) (hp : 0<p) (hp1 : p≤1)
    (hlower : ∀ i w,p*(S.codedMeasure ν).real (S.attractorCylinder w)≤
      (S.codedMeasure ν).real (S.attractorCylinder (i::w)))
    (δ T R : ℝ) (hδ : 0<δ) (hδT : δ≤T) (hR : 0≤R) :
    ∃ B : ℝ,0<B ∧ ∀ w η,η∈Icc δ T → ∀ y : Euclidean d,‖y‖≤R → ∀ n : ℕ,n≤3 →
      ‖iteratedFDeriv ℝ n (normalizedHeatVacancy d S ν w η) y‖≤B := by
  obtain ⟨P,C,hC,hbound⟩ := actual_Uw_common_norm_polynomial_bound d S hd hHom hB hHalf hInto ν
    hcap hE p hp hp1 hlower
  obtain ⟨B,hB,hAll⟩ := polynomial_heat_uniform_C3_bound d P C δ T R hC.le hδ hδT hR
  refine ⟨B,hB,?_⟩
  intro w η hη y hy n hn
  exact hAll _ (normalizedCylinderVacancy_measurable d S ν w) (hbound w) η hη.1 hη.2 y hy n hn

theorem actual_positive_heat_secondJet_compact_closure (hd : 3≤d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (hInto : ∀ i,MapsTo (S.maps i) (closedBall (0 : Euclidean d) 1) (closedBall 0 1))
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (p : ℝ) (hp : 0<p) (hp1 : p≤1)
    (hlower : ∀ i w,p*(S.codedMeasure ν).real (S.attractorCylinder w)≤
      (S.codedMeasure ν).real (S.attractorCylinder (i::w)))
    (δ T : ℝ) (hδ : 0<δ) (hδT : δ≤T) (A : Set (Euclidean d)) (hA : IsCompact A) :
    ∃ hc : ∀ q : List I × Icc δ T,
      ContinuousOn (actualC2Jet (normalizedHeatVacancy d S ν q.1 q.2)) A,
      IsCompact (closure (range (fun q : List I × Icc δ T => compactRestriction A hA
        (actualC2Jet (normalizedHeatVacancy d S ν q.1 q.2)) (hc q)))) := by
  obtain ⟨P,C,hC,hbound⟩ := actual_Uw_common_norm_polynomial_bound d S hd hHom hB hHalf hInto ν
    hcap hE p hp hp1 hlower
  obtain ⟨M,hM⟩ := hA.exists_bound_of_continuousOn (continuous_id.continuousOn : ContinuousOn (fun x : Euclidean d => x) A)
  let U : Set (Euclidean d) := ball 0 (|M|+2)
  have hU : IsOpen U := isOpen_ball
  have hAU : A⊆U := by
    intro x hx
    rw [mem_ball,dist_zero_right]
    exact (hM x hx).trans_lt (by linarith [le_abs_self M])
  let hc : ∀ q : List I × Icc δ T,
      ContinuousOn (actualC2Jet (normalizedHeatVacancy d S ν q.1 q.2)) A := fun q =>
    (actualC2Jet_continuousOn _ U hU
      (actual_normalized_heat_contDiff_three d S hd ν hcap hE q.1 q.2
        (hδ.trans_le q.2.property.1)).contDiffOn).mono hAU
  refine ⟨hc,?_⟩
  exact polynomial_heat_secondJet_compact_closure d
    (fun q : List I × Icc δ T => normalizedCylinderVacancy d S ν q.1)
    (fun q => normalizedCylinderVacancy_measurable d S ν q.1) P C hC.le
    (fun q => hbound q.1) δ T hδ hδT (fun q => q.2) (fun q => q.2.property)
    U A hU hA hAU (|M|+2) (by positivity)
    (fun x hx => by exact (mem_ball_zero_iff.mp hx).le)

end HarmonicMeasure.Annular
