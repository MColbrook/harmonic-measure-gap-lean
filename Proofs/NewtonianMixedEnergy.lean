module

public import NewtonianEquilibrium
public import HeatRealConvolution

@[expose] public section


/-! Genuine normalized Newtonian mixed energy and exact positive-measure
bilinear algebra. Extended values, including singular diagonal values, are
retained throughout. These proofs use only positive-kernel integration. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace HarmonicMeasure.Potential

def newtonianMixedEnergy (d : ℕ) (μ ν : Measure (Euclidean d)) : ℝ≥0∞ :=
  ∫⁻ x, newtonianPotential d ν x ∂μ

theorem newtonianKernel_symm (d : ℕ) (x y : Euclidean d) :
    newtonianKernel d x y = newtonianKernel d y x := by
  unfold newtonianKernel weightedRieszKernel rieszKernel
  rw [edist_comm]

theorem newtonianMixedEnergy_self (d : ℕ) (μ : Measure (Euclidean d)) [SFinite μ] :
    newtonianMixedEnergy d μ μ = newtonianEnergy d μ :=
  (newtonianEnergy_eq_lintegral_potential d μ).symm

theorem newtonianMixedEnergy_symm (d : ℕ) (μ ν : Measure (Euclidean d))
    [SFinite μ] [SFinite ν] : newtonianMixedEnergy d μ ν = newtonianMixedEnergy d ν μ := by
  have hm : Measurable (fun p : Euclidean d × Euclidean d => newtonianKernel d p.1 p.2) :=
    measurable_const.mul (rieszKernel_continuous (d - 2)).measurable
  unfold newtonianMixedEnergy newtonianPotential
  calc
    _ = ∫⁻ y, ∫⁻ x, newtonianKernel d x y ∂μ ∂ν := lintegral_lintegral_swap hm.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro y
      apply lintegral_congr
      intro x
      exact newtonianKernel_symm d x y

theorem newtonianMixedEnergy_add_left (d : ℕ) (μ σ ν : Measure (Euclidean d)) :
    newtonianMixedEnergy d (μ + σ) ν =
      newtonianMixedEnergy d μ ν + newtonianMixedEnergy d σ ν :=
  lintegral_add_measure _ _ _

theorem newtonianMixedEnergy_add_right (d : ℕ) (μ ν σ : Measure (Euclidean d))
    [IsFiniteMeasure ν] [IsFiniteMeasure σ] :
    newtonianMixedEnergy d μ (ν + σ) =
      newtonianMixedEnergy d μ ν + newtonianMixedEnergy d μ σ := by
  unfold newtonianMixedEnergy newtonianPotential
  simp_rw [lintegral_add_measure]
  exact lintegral_add_left (HarmonicMeasure.Heat.newtonianPotential_measurable d ν) _

theorem newtonianMixedEnergy_smul_left (d : ℕ) (a : ℝ≥0∞)
    (μ ν : Measure (Euclidean d)) :
    newtonianMixedEnergy d (a • μ) ν = a * newtonianMixedEnergy d μ ν := by
  exact lintegral_smul_measure _ _

theorem newtonianMixedEnergy_smul_right (d : ℕ) (a : ℝ≥0∞)
    (μ ν : Measure (Euclidean d)) [IsFiniteMeasure ν] :
    newtonianMixedEnergy d μ (a • ν) = a * newtonianMixedEnergy d μ ν := by
  unfold newtonianMixedEnergy newtonianPotential
  simp_rw [lintegral_smul_measure]
  exact lintegral_const_mul a (HarmonicMeasure.Heat.newtonianPotential_measurable d ν)

theorem newtonianEnergy_add (d : ℕ) (μ ν : Measure (Euclidean d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    newtonianEnergy d (μ + ν) = newtonianEnergy d μ +
      2 * newtonianMixedEnergy d μ ν + newtonianEnergy d ν := by
  rw [←newtonianMixedEnergy_self, newtonianMixedEnergy_add_left,
    newtonianMixedEnergy_add_right, newtonianMixedEnergy_add_right,
    newtonianMixedEnergy_symm d ν μ, newtonianMixedEnergy_self, newtonianMixedEnergy_self]
  ring


end HarmonicMeasure.Potential
