module

public import RootExteriorLocalization
public import LocalHeatBounds

@[expose] public section


/-! A genuinely constructed compact smooth root-vacancy localization on
any bounded exterior annulus. It uses a fixed globally smooth Newtonian
cut profile, with exact off-source equality proved before differentiation. -/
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

theorem actual_root_heat_exterior_uniform_C3 (hd : 3≤d)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (R : ℝ) (hR : 1≤R) :
    ∃ B : ℝ,0<B ∧ ∀ t : ℝ,0<t → t≤1 → ∀ x : Euclidean d,1≤‖x‖ → ‖x‖≤R →
      ∀ n : ℕ,n≤3 → ‖iteratedFDeriv ℝ n (normalizedHeatVacancy d S ν [] t) x‖≤B := by
  obtain ⟨L,hL,hComp,M,hM,hMB,hEq⟩ := actual_root_exterior_localization d S hd hHalf ν R hR
  obtain ⟨C,hC,hCB⟩ := actual_Uw_fixed_word_global_bound d S hd ν hcap hE []
  obtain ⟨B,hB,hAll⟩ := local_heat_uniform_C3_bound d 0 C M R (1/8) hC hM.le (by linarith) (by norm_num)
  refine ⟨B,hB,?_⟩
  intro t ht ht1 x hxLo hxHi n hn
  exact hAll _ L (normalizedCylinderVacancy_measurable d S ν []) (by simpa using hCB)
    hL hComp hMB t ht ht1 x hxHi (hEq x hxLo hxHi) n hn

theorem actual_root_heat_exterior_C2_zero_limit (hd : 3≤d)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (R : ℝ) (hR : 1≤R) :
    ∀ ε : ℝ,0<ε → ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),∀ x : Euclidean d,1≤‖x‖ → ‖x‖≤R →
      ∀ n : ℕ,n≤2 → ‖iteratedFDeriv ℝ n (normalizedHeatVacancy d S ν [] t) x-
        iteratedFDeriv ℝ n (normalizedCylinderVacancy d S ν []) x‖≤ε := by
  obtain ⟨L,hL,hComp,M,hM,hMB,hEq⟩ := actual_root_exterior_localization d S hd hHalf ν R hR
  obtain ⟨C,hC,hCB⟩ := actual_Uw_fixed_word_global_bound d S hd ν hcap hE []
  intro ε hε
  filter_upwards [local_heat_C2_approx_uniform d 0 C M R (1/8) hC hM.le (by linarith) (by norm_num) ε hε] with t ht
  intro x hxLo hxHi n hn
  exact ht _ L (normalizedCylinderVacancy_measurable d S ν []) (by simpa using hCB)
    hL hComp hMB x hxHi (hEq x hxLo hxHi) n hn

end HarmonicMeasure.Annular
