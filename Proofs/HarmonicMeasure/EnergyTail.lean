module

public import NewtonianBasic
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

@[expose] public section


/-! Actual finite-energy tails at distance at most 2r tend to zero. The null
diagonal and actual dominated limit are derived from finite singular-kernel
energy, not imposed as tail assumptions. Both genuine Riesz and Newtonian
kernels are instantiated with their exact source normalizations. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal Topology
namespace HarmonicMeasure.Potential
variable {α : Type*} [MetricSpace α] [MeasurableSpace α] [BorelSpace α]
  [SecondCountableTopology α]

def localPairKernelEnergy (K : α×α → ℝ≥0∞) (μ : Measure α) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ z,K z ∂(μ.prod μ).restrict {z | dist z.1 z.2≤2*r}

theorem measurableSet_energyTail (r : ℝ) :
    MeasurableSet {z : α×α | dist z.1 z.2≤2*r} :=
  measurableSet_le measurable_dist measurable_const

theorem ae_pair_ne_of_finite_kernel (K : α×α → ℝ≥0∞) (hK : Measurable K)
    (hdiag : ∀ x,K (x,x)=∞) (μ : Measure α)
    (hE : (∫⁻ z,K z ∂μ.prod μ)≠∞) : ∀ᵐ z ∂μ.prod μ,z.1≠z.2 := by
  filter_upwards [ae_lt_top hK hE] with z hz
  intro heq
  have h : K z=∞ := by
    change K (z.1,z.2)=∞
    rw [←heq,hdiag]
  exact hz.ne h

theorem localPairKernelEnergy_tendsto_zero (K : α×α → ℝ≥0∞) (hK : Measurable K)
    (hdiag : ∀ x,K (x,x)=∞) (μ : Measure α)
    (hE : (∫⁻ z,K z ∂μ.prod μ)≠∞) :
    Tendsto (localPairKernelEnergy K μ) (𝓝 (0 : ℝ)) (𝓝 0) := by
  let F : ℝ → α×α → ℝ≥0∞ := fun r => {z | dist z.1 z.2≤2*r}.indicator K
  have hpoint : ∀ᵐ z ∂μ.prod μ,Tendsto (fun r : ℝ => F r z) (𝓝 0) (𝓝 0) := by
    filter_upwards [ae_pair_ne_of_finite_kernel K hK hdiag μ hE] with z hz
    have hd : 0<dist z.1 z.2 := dist_pos.mpr hz
    have hevent : ∀ᶠ r : ℝ in 𝓝 0,2*r<dist z.1 z.2 := by
      have ht : Tendsto (fun r : ℝ => 2*r) (𝓝 0) (𝓝 0) := by
        have hc : Continuous (fun r : ℝ => 2*r) := by fun_prop
        simpa only [mul_zero] using hc.tendsto (0 : ℝ)
      exact ht.eventually (gt_mem_nhds hd)
    have heq : ∀ᶠ r : ℝ in 𝓝 0,F r z=0 := hevent.mono (fun r hr => by
      simp [F,not_le_of_gt hr])
    exact tendsto_const_nhds.congr' (heq.mono (fun _ hr => hr.symm))
  have hlim := tendsto_lintegral_filter_of_dominated_convergence K
    (Eventually.of_forall (fun r : ℝ => hK.indicator (measurableSet_energyTail r)))
    (Eventually.of_forall (fun r : ℝ => ae_of_all _ (fun z => Set.indicator_le_self _ _ z)))
    hE hpoint
  change Tendsto (fun r : ℝ => ∫⁻ z,K z ∂(μ.prod μ).restrict {z | dist z.1 z.2≤2*r}) (𝓝 0) (𝓝 0)
  simpa only [F,lintegral_indicator (measurableSet_energyTail _),lintegral_zero] using hlim

def localRieszEnergy (q : ℕ) (μ : Measure α) (r : ℝ) : ℝ≥0∞ :=
  localPairKernelEnergy (fun z => rieszKernel q z.1 z.2) μ r

theorem localRieszEnergy_tendsto_zero (q : ℕ) (hq : 0<q) (μ : Measure α)
    (hE : rieszEnergy q μ≠∞) : Tendsto (localRieszEnergy q μ) (𝓝 (0 : ℝ)) (𝓝 0) :=
  localPairKernelEnergy_tendsto_zero _ (rieszKernel_continuous q).measurable
    (fun x => rieszKernel_self q hq x) μ hE

def localNewtonianEnergy (d : ℕ) (μ : Measure (Euclidean d)) (r : ℝ) : ℝ≥0∞ :=
  localPairKernelEnergy (fun z => newtonianKernel d z.1 z.2) μ r

theorem localNewtonianEnergy_tendsto_zero (d : ℕ) (hd : 3≤d)
    (μ : Measure (Euclidean d)) (hE : newtonianEnergy d μ≠∞) :
    Tendsto (localNewtonianEnergy d μ) (𝓝 (0 : ℝ)) (𝓝 0) := by
  have hK : Measurable (fun z : Euclidean d×Euclidean d => newtonianKernel d z.1 z.2) :=
    measurable_const.mul (rieszKernel_continuous (d-2)).measurable
  have hdiag (x : Euclidean d) : newtonianKernel d x x=∞ := by
    simp [newtonianKernel,weightedRieszKernel,rieszKernel_self (d-2) (by omega : 0<d-2),
      (newtonianCoefficient_pos d).ne']
  exact localPairKernelEnergy_tendsto_zero _ hK hdiag μ hE

end HarmonicMeasure.Potential
