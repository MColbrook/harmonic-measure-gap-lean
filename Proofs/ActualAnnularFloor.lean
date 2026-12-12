module

public import ActualAnnularFlux
public import AnnularFluxTest
public import FluxLowerBound
public import HarmonicNeighbourComparison
public import AnnularActualBounds

@[expose] public section


/-! A genuine word-uniform vacancy floor from a compact connected exterior
carrier. The carrier contains the actual Laplacian support of a constructed
unit test; both its Harnack comparison and probability flux are proved here.
The remaining carrier assumptions are geometric and stated explicitly. -/
noncomputable section
open Filter Set MeasureTheory Metric InnerProductSpace
open HarmonicMeasure.SelfSimilar
open scoped ENNReal NNReal Topology ContDiff Laplacian
namespace HarmonicMeasure.Annular
open Potential
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096
variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]
variable (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))

theorem actual_annular_uniform_floor_on_carrier (hd : 3≤d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (A : Set (Euclidean d)) (hA : IsCompact A) (hConn : IsConnected A)
    (hShell : {x : Euclidean d | 1<‖x‖ ∧ ‖x‖≤(5/4 : ℝ)}⊆A)
    (hAV : A⊆ball (0 : Euclidean d) (3/2)\S.attractor) :
    ∃ a : ℝ,0<a ∧ ∀ w : List I,ν (symbolicCylinder w)≠0 →
      ∀ x∈A,a≤normalizedCylinderVacancy d S ν w x := by
  let J := {w : List I // ν (symbolicCylinder w)≠0}
  let f : J → Euclidean d → ℝ := fun w => normalizedCylinderVacancy d S ν w.val
  let V : Set (Euclidean d) := ball (0 : Euclidean d) (3/2)\S.attractor
  have hV : IsOpen V := isOpen_ball.sdiff S.attractor_compact.isClosed
  have hV2 : V⊆ball (0 : Euclidean d) 2\S.attractor := by
    intro x hx
    exact ⟨ball_subset_ball (by norm_num) hx.1,hx.2⟩
  have hF (w : J) : ContDiffOn ℝ (⊤ : ℕ∞) (f w) V :=
    (actual_Uw_contDiffOn_off_attractor d S hd hHom hB ν hcap hE w.val w.property).mono hV2
  have hLap (w : J) (x : Euclidean d) (hx : x∈V) : Δ (f w) x=0 :=
    actual_Uw_harmonic_off_attractor d S hd hHom hB ν hcap hE w.val w.property x (hV2 hx)
  have hPos (w : J) (x : Euclidean d) (_hx : x∈V) : 0≤f w x :=
    normalizedCylinderVacancy_nonnegative d S hd ν hcap hE w.val x
  obtain ⟨D,hD,hCompare⟩ := compact_harmonic_family_comparison (by omega : 0<d)
    A V hA hConn hV hAV f hF hLap hPos
  obtain ⟨φ,hφ,hcφ,hOne,hSupp,hTest⟩ := exists_annular_unit_flux_test d
  let q : Euclidean d → ℝ := Δ φ
  have hq : Integrable q :=
    (continuous_euclidean_laplacian_test d hφ).integrable_of_hasCompactSupport
      (hasCompactSupport_euclidean_laplacian_test d hφ hcφ)
  have hqSupp (x : Euclidean d) (hx : q x≠0) : x∈A := hShell (hTest x hx)
  have hFlux (w : J) : Integrable (fun x => f w x*q x) ∧ (∫ x,f w x*q x)=1 :=
    actual_annular_unit_test_flux d S hd hHom hB ν hcap hE w.val w.property φ hφ hcφ
      (hSupp.trans (ball_subset_ball (by norm_num)))
      (fun x hx => hOne x (closedBall_subset_closedBall (by norm_num) (hHalf hx)))
  obtain ⟨a,ha,hFloor⟩ := uniform_positive_floor_of_flux volume A f q hq hqSupp
    (fun w x hx => hPos w x (hAV hx)) D hD hCompare hFlux
  exact ⟨a,ha,fun w hw x hx => hFloor ⟨w,hw⟩ x hx⟩

end HarmonicMeasure.Annular
