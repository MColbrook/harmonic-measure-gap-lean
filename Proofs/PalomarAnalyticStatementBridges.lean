module

public import PalomarStatementDefinitions
public import HeatRealConvolution
public import HarmonicMeasure.MeasureLocalDimension
public import HarmonicMeasure.Reduction.CurvatureAlgebra

@[expose] public section

set_option backward.proofsInPublic true


/-! Definitional and proved semantic bridges from the compact Mathlib-only
statement to the actual checked analytic library. The heat-vacancy equality
uses the genuine Gaussian convolution theorem; no heat or PDE conclusion
is an additional hypothesis of the canonical specialization. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal Topology InnerProductSpace
namespace PalomarHarmonic

theorem upperHD_eq_native {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) :
    upperHD μ = HarmonicMeasure.upperHausdorffDim μ := rfl

theorem dimensionSupENNReal_eq_native (d : ℕ) :
    dimensionSupENNReal d = HarmonicMeasure.Analytic.dimensionSupENNReal d := by
  unfold dimensionSupENNReal HarmonicMeasure.Analytic.dimensionSupENNReal
  apply le_antisymm
  · refine iSup_le fun U => iSup_le fun hU => iSup_le fun hconn =>
      iSup_le fun hproper => iSup_le fun x => iSup_le fun hx => iSup_le fun hm => ?_
    let V : HarmonicMeasure.Analytic.ProperDomain d := ⟨U, hU, hconn, hproper⟩
    have hm' : HarmonicMeasure.Analytic.harmonicMeasure U hU x ≠ 0 := by
      rw [← exitLaw_eq_harmonicMeasure d U hU x]
      exact hm
    rw [upperHD_eq_native, exitLaw_eq_harmonicMeasure d U hU x]
    exact le_iSup_of_le V (le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le hm' le_rfl)))
  · refine iSup_le fun U => iSup_le fun x => iSup_le fun hx => iSup_le fun hm => ?_
    have hm' : exitLaw d U.carrier x ≠ 0 := by
      rw [exitLaw_eq_harmonicMeasure d U.carrier U.isOpen x]
      exact hm
    exact le_iSup_of_le U.carrier (le_iSup_of_le U.isOpen
      (le_iSup_of_le U.isConnected (le_iSup_of_le U.proper
        (le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le hm'
          (by rw [upperHD_eq_native, exitLaw_eq_harmonicMeasure d U.carrier U.isOpen x])))))))

theorem D_eq_native (d : ℕ) : D d = HarmonicMeasure.Analytic.dimensionSup d := by
  exact congrArg ENNReal.toReal (dimensionSupENNReal_eq_native d)

theorem mu_eq_canonical (d : ℕ) (hd : 3 ≤ d) (K : Set (E d))
    (hK : IsCompact K) (hcap : capacity d K ≠ 0) :
    mu d hd K hK hcap =
      HarmonicMeasure.Potential.canonicalEquilibriumProbability d hd K hK hcap :=
  equilibrium_pushforward_eq_canonical d hd K hK hcap

theorem charge_eq_canonical (d : ℕ) (hd : 3 ≤ d) (K : Set (E d))
    (hK : IsCompact K) (hcap : capacity d K ≠ 0) :
    charge d hd K hK hcap =
      HarmonicMeasure.Potential.canonicalCapacitaryMeasure d hd K hK := by
  rw [charge, mu_eq_canonical, capacity_eq_native]
  exact (HarmonicMeasure.Potential.canonicalCapacitaryMeasure_eq_capacity_smul_probability
    d hd K hK hcap).symm

theorem potential_eq_native (d : ℕ) (μ : Measure (E d)) (x : E d) :
    potential d μ x = HarmonicMeasure.Potential.newtonianPotential d μ x := rfl

theorem heatKernel_eq_native (d : ℕ) (t : ℝ) (x : E d) :
    heatKernel d t x = HarmonicMeasure.Heat.kernel d t x := rfl

theorem heat_eq_native (d : ℕ) (F : E d → ℝ) (t : ℝ) (x : E d) :
    heat d F t x = HarmonicMeasure.Heat.realHeat d t F x := rfl

theorem density_eq_native (d : ℕ) (μ : Measure (E d)) (t : ℝ) (x : E d) :
    density d μ t x = HarmonicMeasure.Heat.density d μ t x := rfl

theorem vacancy_eq_native (d : ℕ) (hd : 3 ≤ d) (μ : Measure (E d))
    [IsFiniteMeasure μ] (hU : ∀ x, potential d μ x ≤ 1) {t : ℝ} (ht : 0 < t) :
    vacancy d μ t = HarmonicMeasure.Heat.vacancy d μ t := by
  funext x
  exact (HarmonicMeasure.Heat.vacancy_eq_heat_convolution d hd μ hU ht x).2.symm

theorem vacancy_charge_eq_native (d : ℕ) (hd : 3 ≤ d) (K : Set (E d))
    (hK : IsCompact K) (hcap : capacity d K ≠ 0) {t : ℝ} (ht : 0 < t) :
    vacancy d (charge d hd K hK hcap) t =
      HarmonicMeasure.Heat.vacancy d
        (HarmonicMeasure.Potential.canonicalCapacitaryMeasure d hd K hK) t := by
  rw [charge_eq_canonical]
  obtain ⟨g, hfinite, _hreg, _hs, _hmg, _hmc, _hmv, hU, _rest⟩ :=
    HarmonicMeasure.Potential.canonicalCapacitaryMeasure_source_data d hd K hK
  letI : IsFiniteMeasure
      (HarmonicMeasure.Potential.canonicalCapacitaryMeasure d hd K hK) := hfinite
  exact vacancy_eq_native d hd _ hU ht

theorem H_eq_native {d : ℕ} (v : E d → ℝ) (x : E d) :
    H v x = HarmonicMeasure.Reduction.rawHessian v x := rfl

theorem traceH_eq_native {d : ℕ} (v : E d → ℝ) (x : E d) :
    traceH v x = HarmonicMeasure.Reduction.hessianTrace v x := rfl

theorem W_eq_native {d : ℕ} (v : E d → ℝ) (x : E d) :
    W v x = HarmonicMeasure.Reduction.energyWeight v x := rfl

theorem unitGradient_eq_native {d : ℕ} (g : E d) :
    unitGradient g = HarmonicMeasure.Reduction.unitGradient g := rfl

theorem Hnn_eq_native {d : ℕ} (v : E d → ℝ) (x : E d) :
    Hnn v x = HarmonicMeasure.Reduction.normalSecond
      (HarmonicMeasure.Reduction.rawHessian v x) (gradient v x) := rfl

theorem curvature_eq_native {d : ℕ} (v : E d → ℝ) (x : E d) :
    curvature v x = HarmonicMeasure.Reduction.curvature v x := by
  unfold curvature HarmonicMeasure.Reduction.curvature
    HarmonicMeasure.Reduction.pointCurvature
  by_cases hg : 0 < ‖gradient v x‖
  · rw [if_pos hg]
    rfl
  · rw [if_neg hg]
    have hz : gradient v x = 0 := norm_eq_zero.mp
      (le_antisymm (le_of_not_gt hg) (norm_nonneg _))
    simp [W, hz]

theorem localLogRatio_eq_native {d : ℕ} (μ : Measure (E d)) (x : E d) (r : ℝ) :
    localLogRatio μ x r = HarmonicMeasure.localLogRatio μ x r := rfl

theorem ExactDim_iff_native {d : ℕ} (μ : Measure (E d)) (s : NNReal) :
    ExactDim μ s ↔ HarmonicMeasure.IsExactDimensional μ s := Iff.rfl

end PalomarHarmonic
