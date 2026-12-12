module

public import NewtonianSmoothCut
public import NewtonianRepresentative

@[expose] public section


/-! Literal Newtonian potentials away from the compact source. Atomic source
measures are allowed: the required zero mass at each evaluation point is
proved from separation, not silently imposed globally. The ENNReal potential
is proved finite and identified pointwise before using its real value. -/
noncomputable section
open Filter Set MeasureTheory Metric
open scoped ContDiff Topology ENNReal
namespace HarmonicMeasure.Potential

theorem no_atom_outside_carried_set {d : ℕ} (μ : Measure (Euclidean d))
    (K : Set (Euclidean d)) (hμ : μ Kᶜ=0) {x : Euclidean d} (hx : x∉K) :
    μ {x}=0 := by
  apply le_antisymm _ bot_le
  calc
    μ {x}≤μ Kᶜ := measure_mono (Set.singleton_subset_iff.mpr hx)
    _=0 := hμ

theorem integrable_newtonian_of_separated (d : ℕ) {δ : ℝ} (hδ : 0<δ)
    (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    (K : Set (Euclidean d)) (hK : IsCompact K) (hμ : μ Kᶜ=0)
    (x : Euclidean d) (hsep : ∀ y∈K,2*δ≤‖x-y‖) :
    Integrable (fun y => newtonianFundamental d (x-y)) μ := by
  have hi := HarmonicMeasure.integrable_continuous_of_compact_carried μ K hK hμ
    ((cutNewtonianProfile_contDiff d hδ).continuous.comp (continuous_const.sub continuous_id)
      : Continuous (fun y => cutNewtonianProfile d δ (x-y)))
  apply hi.congr
  filter_upwards [show ∀ᵐ y ∂μ,y∈K from ae_iff.mpr hμ] with y hy
  exact cutNewtonianProfile_eq_outer d hδ (x-y) (hsep y hy)

theorem realNewtonianPotential_eq_cut_of_separated (d : ℕ) {δ : ℝ} (hδ : 0<δ)
    (μ : Measure (Euclidean d)) (K : Set (Euclidean d)) (hμ : μ Kᶜ=0)
    (x : Euclidean d) (hsep : ∀ y∈K,2*δ≤‖x-y‖) :
    realNewtonianPotential d μ x=cutNewtonianPotential d δ μ x := by
  apply integral_congr_ae
  filter_upwards [show ∀ᵐ y ∂μ,y∈K from ae_iff.mpr hμ] with y hy
  exact (cutNewtonianProfile_eq_outer d hδ (x-y) (hsep y hy)).symm

theorem newtonianPotential_eq_of_separated (d : ℕ) (hd : 3≤d) {δ : ℝ} (hδ : 0<δ)
    (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    (K : Set (Euclidean d)) (hK : IsCompact K) (hμ : μ Kᶜ=0)
    (x : Euclidean d) (hsep : ∀ y∈K,2*δ≤‖x-y‖) :
    newtonianPotential d μ x=ENNReal.ofReal (cutNewtonianPotential d δ μ x) ∧
      newtonianPotential d μ x≠(⊤ : ℝ≥0∞) ∧
      (newtonianPotential d μ x).toReal=cutNewtonianPotential d δ μ x := by
  have hx : x∉K := by
    intro hx
    have hs := hsep x hx
    simp only [sub_self,norm_zero] at hs
    linarith
  have hi := integrable_newtonian_of_separated d hδ μ K hK hμ x hsep
  have hr := realNewtonianPotential_eq_cut_of_separated d hδ μ K hμ x hsep
  have he := (ofReal_realNewtonianPotential_eq_of_no_atom d hd μ x
    (no_atom_outside_carried_set μ K hμ hx) hi).symm
  rw [hr] at he
  refine ⟨he,by rw [he];exact ENNReal.ofReal_ne_top,?_⟩
  rw [he,ENNReal.toReal_ofReal]
  rw [←hr]
  exact realNewtonianPotential_nonneg d μ x

theorem newtonianPotential_local_cut (d : ℕ) (hd : 3≤d)
    (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    (K : Set (Euclidean d)) (hK : IsCompact K) (hμ : μ Kᶜ=0)
    (x : Euclidean d) (hx : x∉K) :
    ∃ δ : ℝ,0<δ ∧ ∃ ε : ℝ,0<ε ∧ ∀ z∈ball x ε,
      newtonianPotential d μ z≠(⊤ : ℝ≥0∞) ∧
      (newtonianPotential d μ z).toReal=cutNewtonianPotential d δ μ z := by
  obtain ⟨a,ha,hball⟩ := Metric.isOpen_iff.mp hK.isClosed.isOpen_compl x hx
  have hsep : ∀ y∈K,a≤‖x-y‖ := by
    intro y hy
    apply le_of_not_gt
    intro hn
    have hyb : y∈ball x a := by simpa only [mem_ball,dist_eq_norm,norm_sub_rev] using hn
    exact hball hyb hy
  refine ⟨a/4,by positivity,a/2,by positivity,?_⟩
  intro z hz
  have hz' : ‖x-z‖<a/2 := by simpa only [mem_ball,dist_eq_norm,norm_sub_rev] using hz
  have hzs : ∀ y∈K,2*(a/4)≤‖z-y‖ := by
    intro y hy
    have htri := norm_add_le (x-z) (z-y)
    have he : x-z+(z-y)=x-y := by abel
    rw [he] at htri
    linarith [hsep y hy]
  exact (newtonianPotential_eq_of_separated d hd (by positivity : 0<a/4) μ K hK hμ z hzs).2

theorem newtonianPotential_contDiffOn_compl (d : ℕ) (hd : 3≤d)
    (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    (K : Set (Euclidean d)) (hK : IsCompact K) (hμ : μ Kᶜ=0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (newtonianPotential d μ x).toReal) Kᶜ := by
  intro x hx
  obtain ⟨δ,hδ,ε,hε,he⟩ := newtonianPotential_local_cut d hd μ K hK hμ x hx
  have hae : (fun z => (newtonianPotential d μ z).toReal)=ᶠ[𝓝 x]
      cutNewtonianPotential d δ μ := by
    filter_upwards [Metric.ball_mem_nhds x hε] with z hz
    exact (he z hz).2
  exact ((cutNewtonianPotential_contDiff d hδ μ K hK hμ).contDiffAt.congr_of_eventuallyEq hae).contDiffWithinAt

end HarmonicMeasure.Potential
