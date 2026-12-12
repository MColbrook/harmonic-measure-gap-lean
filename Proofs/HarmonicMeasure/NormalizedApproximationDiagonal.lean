module

public import HarmonicMeasure.NormalizedSelfSimilarApproximation
public import HarmonicMeasure.MovingCompactCapacity
public import ApproximationStageSelection
public import SelectedDimensionLowerLimit

@[expose] public section


/-! The genuine moving-carrier diagonal, not an assumed convergence field.
Eta and a late stage are selected from actual dimensional families. Actual
selected energy/proximity bounds then feed Prokhorov, energy lower
semicontinuity and the unique canonical minimizer through the proved moving-
carrier theorem, deriving capacity and both weak limits for the diagonal. -/
noncomputable section
open Filter Set Function MeasureTheory Metric
open HarmonicMeasure.Potential HarmonicMeasure.WitnessEntropy
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

set_option backward.isDefEq.respectTransparency false in
 theorem exists_normalized_approximation_of_dimensional_families
    (d : ℕ) [NeZero d] (hd : 3 ≤ d)
    (E : Set (GridSpace d)) (hE : IsCompact E) (hcapE : newtonianCapacityOn d E≠0)
    (hz : ∀ x∈E,‖x‖ ≤ (1/4 : ℝ)) (A : ℕ → ℝ) (hA : ∀ j,2 ≤ A j)
    (s M0 : ℕ → ℝ) (target : ℝ) (hs : ∀ j,0 ≤ s j) (hM0 : ∀ j,0 < M0 j)
    (hTarget : Tendsto s atTop (𝓝 target))
    (hFamily : ∀ j η,0 < η → Nonempty
      (NormalizedDimensionalApproximation d hd E hE hcapE (s j) (4*s j*η/M0 j))) :
    Nonempty (NormalizedSelfSimilarApproximation d hd E hE hcapE A target) := by
  let E0 := newtonianEnergy d
    (canonicalEquilibriumProbability d hd E hE hcapE : Measure (GridSpace d))
  have hE0finite : E0≠⊤ := by
    rw [show E0=(newtonianCapacityOn d E)⁻¹ from canonicalEquilibriumProbability_energy d hd E hE hcapE]
    exact ENNReal.inv_ne_top.mpr hcapE
  let ε := fun j : ℕ => (((j+1 : ℕ) : ℝ))⁻¹
  have hε (j : ℕ) : 0 < ε j := by dsimp only [ε];positivity
  have hεzero : Tendsto ε atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).inv_tendsto_atTop
  have hSelection (j : ℕ) : ∃ η : ℝ,0 < η ∧ η < 1 ∧
      ∃ D : NormalizedDimensionalApproximation d hd E hE hcapE (s j) (4*s j*η/M0 j),
      ∃ n : ℕ,j ≤ n ∧ max 4 (2*A j) ≤ (D.L n : ℝ) ∧
        newtonianEnergy d (canonicalEquilibriumProbability d hd (D.system n).attractor
          (D.system n).attractor_compact (D.nonpolar n) : Measure (GridSpace d)) ≤ E0+ENNReal.ofReal (ε j) ∧
        (coarseMesh (D.stage n) : ℝ) ≤ ε j ∧ s j-ε j ≤ (D.dimension n : ℝ) := by
    obtain ⟨η,hη,_hηmax,hη1,hSelect⟩ := exists_bandwidth_for_eventual_stage_selection
      (s j) (M0 j) (ε j) 1 (hs j) (hM0 j) (hε j) zero_lt_one
    obtain ⟨D⟩ := hFamily j η hη
    have hEnergy : ∀ᶠ n in atTop,
        newtonianEnergy d (canonicalEquilibriumProbability d hd (D.system n).attractor
          (D.system n).attractor_compact (D.nonpolar n) : Measure (GridSpace d)) ≤ E0+ENNReal.ofReal (ε j) := by
      have hRoom : E0 < E0+ENNReal.ofReal (ε j) :=
        ENNReal.lt_add_right hE0finite (ENNReal.ofReal_pos.mpr (hε j)).ne'
      exact (D.energy_tendsto.eventually (gt_mem_nhds hRoom)).mono (fun _ hn => hn.le)
    have hMesh : ∀ᶠ n in atTop,(coarseMesh (D.stage n) : ℝ) ≤ ε j :=
      ((coarseMesh_tendsto_zero.comp D.stage_tendsto).eventually_lt_const (hε j)).mono (fun _ hn => hn.le)
    have hConstraints : ∀ᶠ n in atTop,max 4 (2*A j) ≤ (D.L n : ℝ) ∧
        newtonianEnergy d (canonicalEquilibriumProbability d hd (D.system n).attractor
          (D.system n).attractor_compact (D.nonpolar n) : Measure (GridSpace d)) ≤ E0+ENNReal.ofReal (ε j) ∧
        (coarseMesh (D.stage n) : ℝ) ≤ ε j :=
      (D.L_tendsto.eventually_ge_atTop (max 4 (2*A j))).and (hEnergy.and hMesh)
    obtain ⟨n,hn,hCn,hDim⟩ := hSelect (fun n => (D.dimension n : ℝ)) _
      D.dimension_lower hConstraints j
    exact ⟨η,hη,hη1,D,n,hn,hCn.1,hCn.2.1,hCn.2.2,hDim⟩
  choose η hη hη1 D index hIndex hL hEnergy hMesh hDim using hSelection
  let Sn := fun j => (D j).system (index j)
  let Kn := fun j => (Sn j).attractor
  let hcap := fun j => (D j).nonpolar (index j)
  let β := fun j => canonicalEquilibriumProbability d hd (Kn j) (Sn j).attractor_compact (hcap j)
  have hBudgetLimit : Tendsto (fun j => E0+ENNReal.ofReal (ε j)) atTop (𝓝 E0) := by
    have hz := (ENNReal.continuous_ofReal.tendsto 0).comp hεzero
    simpa only [Function.comp_def,ENNReal.ofReal_zero,add_zero] using tendsto_const_nhds.add hz
  have hBetaEnergy : limsup (fun j => newtonianEnergy d (β j : Measure (GridSpace d))) atTop ≤
      (newtonianCapacityOn d E)⁻¹ := by
    have hb : limsup (fun j => newtonianEnergy d (β j : Measure (GridSpace d))) atTop ≤ E0 :=
      (limsup_le_limsup (Eventually.of_forall hEnergy)).trans_eq hBudgetLimit.limsup_eq
    simpa only [E0,canonicalEquilibriumProbability_energy] using hb
  have hEB : E⊆Metric.closedBall 0 (1/2 : ℝ) := by
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (hz x hx).trans (by norm_num)
  have hKB (j : ℕ) : Kn j⊆Metric.closedBall 0 (1/2 : ℝ) :=
    ((D j).half_ball (index j)).trans Metric.ball_subset_closedBall
  have hClose (j : ℕ) : Kn j⊆Metric.cthickening (ε j) E :=
    ((D j).near_source (index j)).trans (Metric.cthickening_mono (hMesh j) E)
  obtain ⟨hCap,hProb,hCharge⟩ := capacities_equilibrium_and_charges_tendsto_of_energy_witnesses
    d hd (Metric.closedBall 0 (1/2 : ℝ)) E (isCompact_closedBall _ _) hE hcapE hEB
    Kn (fun j => (Sn j).attractor_compact) hcap hKB ε hεzero (Eventually.of_forall hClose)
    β (fun j => canonicalEquilibriumProbability_carried d hd (Kn j) (Sn j).attractor_compact (hcap j))
    hBetaEnergy
  let dim := fun j => (D j).dimension (index j)
  have hExact (j : ℕ) : HarmonicMeasure.IsExactDimensional (β j : Measure (GridSpace d)) (dim j) ∧
      HarmonicMeasure.upperHausdorffDim (β j : Measure (GridSpace d))=(dim j : ENNReal) :=
    (D j).exact_dimension (index j)
  have hDimBound (j : ℕ) : (dim j : ℝ) ≤ d := by
    have hb := HarmonicMeasure.upperHausdorffDim_euclidean_toReal_le d (β j : Measure (GridSpace d))
    rw [(hExact j).2] at hb
    simpa only [ENNReal.coe_toReal] using hb
  have hLiminf : target ≤ liminf (fun j => (dim j : ℝ)) atTop :=
    selected_dimension_liminf_real s ε (fun j => (dim j : ℝ)) target d hTarget hεzero
      (Eventually.of_forall hDim) (Eventually.of_forall hDimBound)
  have hLiminfENN : ENNReal.ofReal target ≤ liminf (fun j => (dim j : ENNReal)) atTop := by
    simpa only [ENNReal.ofReal_coe_nnreal] using
      selected_dimension_liminf_ennreal s ε (fun j => (dim j : ℝ)) target hTarget hεzero
        (Eventually.of_forall hDim)
  refine ⟨{
    card := fun j => (D j).card (index j)
    system := Sn
    half_ball := fun j => (D j).half_ball (index j)
    homotheties := fun j => (D j).homotheties (index j)
    separated_two := ?_
    into_two := ?_
    separated_prescribed := ?_
    into_prescribed := ?_
    nonpolar := hcap
    capacity_tendsto := hCap
    probability_tendsto := hProb
    charge_tendsto := hCharge
    dimension := dim
    exact_dimension := hExact
    dimension_liminf := hLiminf
    dimension_liminf_ennreal := hLiminfENN
  }⟩
  · intro j
    exact ((D j).expanded_ball_geometry (index j) 2 (by norm_num) (by
      norm_num
      exact_mod_cast (D j).four_le (index j))).1
  · intro j
    exact ((D j).expanded_ball_geometry (index j) 2 (by norm_num) (by
      norm_num
      exact_mod_cast (D j).four_le (index j))).2
  · intro j
    exact ((D j).expanded_ball_geometry (index j) (A j) (by linarith only [hA j])
      ((le_max_right 4 (2*A j)).trans (hL j))).1
  · intro j
    exact ((D j).expanded_ball_geometry (index j) (A j) (by linarith only [hA j])
      ((le_max_right 4 (2*A j)).trans (hL j))).2

end HarmonicMeasure.Approximation
