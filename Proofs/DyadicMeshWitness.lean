module

public import DyadicWitnessScales
public import DyadicWitnessLimits
public import MeshWitnessConditions
public import Mathlib.Order.Filter.AtTopBot.Archimedean

@[expose] public section


/-! Direct source-data adapter: literal dyadic fine/coarse meshes and band
ratio imply the exact finite witness record used by the physical dimension
limit. No entropy estimate or Brownian matching result is an input. -/
noncomputable section
open Filter
open scoped Topology
namespace HarmonicMeasure.WitnessEntropy
set_option maxHeartbeats 600000

theorem dyadic_mesh_witness_conditions {I : Type*}
    (p w mesh scale level : I → ℝ) (fine : Finset I) (s C stage C0 η : ℝ)
    (hStage : 0 ≤ stage)
    (hw : ∀i,0 ≤ w i) (hwp : ∀i,w i ≤ p i)
    (hFineLevel : ∀i∈fine,stage ≤ level i ∧ level i ≤ C0*stage)
    (hFineMesh : ∀i∈fine,mesh i=(2 : ℝ)^(-level i))
    (hCoarseMesh : ∀i∉fine,mesh i=(2 : ℝ)^(-Real.sqrt stage))
    (hScale : ∀i∈fine,0 < scale i) (hMass : ∀i∈fine,w i ≤ C*(scale i)^s)
    (hBandRatio : ∀i∈fine,scale i/mesh i ≤ (2 : ℝ)^(η*stage+2))
    (hCoarseZero : ∀i∉fine,w i=0) :
    MeshWitnessConditions p w mesh scale fine s C (stage*Real.log 2) (C0*(stage*Real.log 2))
      (Real.sqrt stage*Real.log 2) (η*(stage*Real.log 2)+2*Real.log 2) := by
  classical
  have hMeshPos (i : I) : 0 < mesh i := by
    by_cases hi : i∈fine
    · rw [hFineMesh i hi]
      exact Real.rpow_pos_of_pos (by norm_num) _
    · rw [hCoarseMesh i hi]
      exact Real.rpow_pos_of_pos (by norm_num) _
  refine {
    nonnegative := hw
    dominated := hwp
    mesh_positive := hMeshPos
    mesh_le_one := ?_
    coarse_nonnegative := mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by norm_num))
    fine_scale_positive := hScale
    fine_mass := hMass
    bandwidth_control := ?_
    fine_log_lower := ?_
    fine_log_upper := ?_
    coarse_log_upper := ?_
    coarse_witness_zero := hCoarseZero
  }
  · intro i
    by_cases hi : i∈fine
    · rw [hFineMesh i hi]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (hStage.trans (hFineLevel i hi).1))
    · rw [hCoarseMesh i hi]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (Real.sqrt_nonneg _))
  · intro i hi
    have h := log_scale_bandwidth_of_ratio (mesh i) (scale i) (η*stage+2) (hMeshPos i) (hScale i hi) (hBandRatio i hi)
    convert h using 1 <;> ring
  · intro i hi
    rw [hFineMesh i hi]
    exact (dyadic_fine_log_bounds (level i) stage C0 (hFineLevel i hi).1 (hFineLevel i hi).2).1
  · intro i hi
    rw [hFineMesh i hi]
    exact (dyadic_fine_log_bounds (level i) stage C0 (hFineLevel i hi).1 (hFineLevel i hi).2).2
  · intro i hi
    rw [hCoarseMesh i hi,dyadic_coarse_log]

theorem dyadic_stage_normalization_tendsto_atTop {α : Type*} (F : Filter α)
    (stage : α → ℝ) (hStage : Tendsto stage F atTop) :
    Tendsto (fun n => stage n*Real.log 2) F atTop :=
  hStage.atTop_mul_const' (Real.log_pos (by norm_num : (1 : ℝ)<2))

theorem shifted_dyadic_stage_tendsto_atTop (offset : ℕ) :
    Tendsto (fun n : ℕ => ((n+offset : ℕ) : ℝ)*Real.log 2) atTop atTop := by
  apply dyadic_stage_normalization_tendsto_atTop atTop (fun n : ℕ => ((n+offset : ℕ) : ℝ))
  exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat offset)

end HarmonicMeasure.WitnessEntropy
