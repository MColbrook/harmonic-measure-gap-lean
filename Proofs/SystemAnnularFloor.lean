module

public import AnnularConnectedCarrier
public import ActualAnnularFloor
public import AnnularHeatFloor

@[expose] public section


/-! Genuine word-uniform zero-time and heat vacancy floors from the actual
normalized self-similar geometry and minimizing equilibrium probability.
The compact connected carrier, local comparisons and unit source flux are
all constructed. No desired positivity or p_* premise is required. -/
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
variable {I : Type*} [Fintype I] [DecidableEq I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]
variable (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))

theorem actual_annular_uniform_vacancy_floor (hd : 3≤d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (hInto : ∀ i,S.maps i '' closedBall (0 : Euclidean d) 2⊆ball (0 : Euclidean d) 1)
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹) :
    ∃ a : ℝ,0<a ∧ ∀ w : List I,ν (symbolicCylinder w)≠0 →
      ∀ x∈annularCore d S,a≤normalizedCylinderVacancy d S ν w x := by
  obtain ⟨A,hA,hConn,hCore,hShell,hAV⟩ :=
    exists_compact_connected_annular_carrier d (by omega) S hHom hB hHalf hInto
  obtain ⟨a,ha,hFloor⟩ := actual_annular_uniform_floor_on_carrier d S hd hHom hB hHalf ν hcap hE
    A hA hConn hShell hAV
  exact ⟨a,ha,fun w hw x hx => hFloor w hw x (hCore hx)⟩

theorem actual_annular_uniform_heat_floor (hd : 3≤d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (hInto : ∀ i,S.maps i '' closedBall (0 : Euclidean d) 2⊆ball (0 : Euclidean d) 1)
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹) :
    ∃ b : ℝ,0<b ∧ ∀ w : List I,ν (symbolicCylinder w)≠0 →
      ∀ η : ℝ,0<η → η≤1 → ∀ x∈annularCore d S,b≤normalizedHeatVacancy d S ν w η x := by
  obtain ⟨a,ha,hFloor⟩ := actual_annular_uniform_vacancy_floor d S hd hHom hB hHalf hInto ν hcap hE
  exact actual_annular_uniform_heat_floor_of_core_floor d S hd hHom hB hHalf ν hcap hE a ha hFloor

end HarmonicMeasure.Annular
