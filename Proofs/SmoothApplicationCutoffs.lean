module

public import HarmonicMeasure.Reduction.CurvatureRegularity
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section


/-! A genuine compact smooth main-application cutoff supported in the unit
ball and equal one near a compact subset of the closed half-unit ball.
Reuses Sebastien Gouezel's Mathlib smooth Urysohn theorem (Apache-2.0). -/
noncomputable section
open Filter Set Metric
open HarmonicMeasure.Reduction
open scoped Topology ContDiff
namespace HarmonicMeasure.Heat

theorem exists_unit_supported_smooth_cutoff (d : ℕ)
    (K : Set (Ambient d)) (hK : IsCompact K)
    (hHalf : K⊆closedBall (0 : Ambient d) (1/2)) :
    ∃ ψ : Ambient d → ℝ,ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      (∀ x,0≤ψ x) ∧ (∀ x,ψ x≤1) ∧
      (∀ y∈K,∀ᶠ x in 𝓝 y,ψ x=1) ∧ tsupport ψ⊆ball (0 : Ambient d) 1 := by
  have hKO : K⊆ball (0 : Ambient d) 1 := hHalf.trans (closedBall_subset_ball (by norm_num))
  obtain ⟨U,hU,hKU,hUO,hUc⟩ := exists_open_between_and_isCompact_closure hK isOpen_ball hKO
  obtain ⟨W,hW,hKW,hWU,_hWc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨ψ,hψ,hRange,hSupp,hOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hU isClosed_closure hWU
  have hT : tsupport ψ=closure U := by rw [tsupport,hSupp]
  have hcψ : HasCompactSupport ψ := by rw [HasCompactSupport,hT];exact hUc
  refine ⟨ψ,hψ,hcψ,fun x => (hRange (mem_range_self x)).1,
    fun x => (hRange (mem_range_self x)).2,?_,hT ▸ hUO⟩
  intro y hy
  filter_upwards [hW.mem_nhds (hKW hy)] with x hx
  exact (hOne x).mp (subset_closure hx)

theorem exists_wide_smooth_cutoff (d : ℕ) :
    ∃ ψ : Ambient d → ℝ,ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      (∀ x,0≤ψ x) ∧ (∀ x,ψ x≤1) ∧
      (∀ y∈closedBall (0 : Ambient d) 2,∀ᶠ x in 𝓝 y,ψ x=1) ∧
      tsupport ψ⊆ball (0 : Ambient d) 3 := by
  have hK : IsCompact (closedBall (0 : Ambient d) 2) := isCompact_closedBall _ _
  have hKO : closedBall (0 : Ambient d) 2 ⊆ ball (0 : Ambient d) 3 :=
    closedBall_subset_ball (by norm_num)
  obtain ⟨U,hU,hKU,hUO,hUc⟩ := exists_open_between_and_isCompact_closure hK isOpen_ball hKO
  obtain ⟨W,hW,hKW,hWU,_hWc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨ψ,hψ,hRange,hSupp,hOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hU isClosed_closure hWU
  have hT : tsupport ψ=closure U := by rw [tsupport,hSupp]
  have hcψ : HasCompactSupport ψ := by rw [HasCompactSupport,hT];exact hUc
  refine ⟨ψ,hψ,hcψ,fun x => (hRange (mem_range_self x)).1,
    fun x => (hRange (mem_range_self x)).2,?_,hT ▸ hUO⟩
  intro y hy
  filter_upwards [hW.mem_nhds (hKW hy)] with x hx
  exact (hOne x).mp (subset_closure hx)

end HarmonicMeasure.Heat
