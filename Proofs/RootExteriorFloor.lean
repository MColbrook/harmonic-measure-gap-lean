module

public import NewtonianExitBarrier
public import CodedHeatNormalization
public import RootExteriorHeat

@[expose] public section


/-! A genuine uniform exterior floor for the literal normalized equilibrium
vacancy. A capacitary sphere of radius 3/4 is an actual Brownian barrier;
its exact Newtonian normalization cancels. No escape-probability or
pointwise positivity bound is assumed. -/
noncomputable section
open Filter Set MeasureTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.SelfSimilar
open scoped ENNReal NNReal Topology ContDiff
namespace HarmonicMeasure.Potential
open HarmonicMeasure.Heat
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

theorem actual_canonical_potential_exterior_upper (d : ℕ) (hd : 3≤d)
    (K : Set (Euclidean d)) (hK : IsCompact K) (hHalf : K⊆closedBall (0 : Euclidean d) (1/2))
    (x : Euclidean d) (hx : 1≤‖x‖) :
    (newtonianPotential d (canonicalCapacitaryMeasure d hd K hK) x).toReal≤(3/4 : ℝ)^(d-2) := by
  let σ := canonicalCapacitaryMeasure d hd (sphere (0 : Euclidean d) (3/4)) (isCompact_sphere _ _)
  obtain ⟨g,hfinite,_hregular,_hcarried,_hmassEnergy,_hmassCap,_hmassVar,hσUpper,_hdata⟩ :=
    canonicalCapacitaryMeasure_source_data d hd (sphere (0 : Euclidean d) (3/4)) (isCompact_sphere _ _)
  letI : IsFiniteMeasure σ := hfinite
  have hBarrier (y : Euclidean d) (hy : y∈K) : newtonianPotential d σ y=1 :=
    canonical_sphere_potential_one_inside d hd (by norm_num : (0 : ℝ)<3/4) y
      (closedBall_subset_ball (by norm_num) (hHalf hy))
  have hxK : x∉K := by
    intro hxK
    have hn : ‖x‖≤(1/2 : ℝ) := by simpa only [mem_closedBall,dist_zero_right] using hHalf hxK
    linarith
  have hBound := actual_canonical_potential_le_barrier d hd K hK σ hBarrier x hxK
  have hσFinite : newtonianPotential d σ x≠⊤ := ne_of_lt ((hσUpper x).trans_lt (by simp))
  have hReal := ENNReal.toReal_mono hσFinite hBound
  rw [canonical_sphere_real_potential_outer d hd (3/4) (by norm_num) x (by linarith)] at hReal
  exact hReal.trans (div_le_self (by positivity) (one_le_pow₀ hx))

theorem three_quarter_pow_lt_one (d : ℕ) (hd : 3≤d) : (3/4 : ℝ)^(d-2)<1 :=
  pow_lt_one₀ (by norm_num) (by norm_num) (by omega)

end HarmonicMeasure.Potential
namespace HarmonicMeasure.Annular
open Potential
variable {I : Type*} [Fintype I] [Nonempty I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]
variable (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))

theorem actual_root_vacancy_exterior_lower (hd : 3≤d)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹) :
    let a : ℝ := (newtonianCapacityOn d S.attractor).toReal⁻¹*(1-(3/4 : ℝ)^(d-2))
    0<a ∧ ∀ x : Euclidean d,1≤‖x‖ → a≤normalizedCylinderVacancy d S ν [] x := by
  dsimp only
  have hCfin := newtonianCapacityOn_ne_top d S.attractor S.attractor_compact
    (nonempty_of_newtonianCapacityOn_ne_zero d S.attractor hcap)
  have hC : 0<(newtonianCapacityOn d S.attractor).toReal := ENNReal.toReal_pos hcap hCfin
  refine ⟨mul_pos (inv_pos.mpr hC) (sub_pos.mpr (three_quarter_pow_lt_one d hd)),?_⟩
  intro x hx
  rw [Heat.coded_root_vacancy_eq_canonical_normalization d S hd ν hcap hE x]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (actual_canonical_potential_exterior_upper d hd S.attractor S.attractor_compact hHalf x hx) 1) (inv_pos.mpr hC).le

end HarmonicMeasure.Annular
