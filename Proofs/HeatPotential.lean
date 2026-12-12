module

public import HeatNewtonianKernel
public import HeatKernelIntegration
public import NewtonianEquilibrium
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section


/-! Actual heat-tail representation of the extended Newtonian potential.
Tonelli is applied to the literal positive kernels, with the infinite diagonal
retained. The real source integral is proved integrable for every positive time. -/
noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ENNReal
namespace HarmonicMeasure.Heat

def regularizedPotential (d : ℕ) (μ : Measure (Ambient d)) (τ : ℝ) (x : Ambient d) : ℝ≥0∞ :=
  ∫⁻ t in Ioi τ,ENNReal.ofReal (density d μ t x)

theorem newtonianPotential_eq_lintegral_heat (d : ℕ) (hd : 3≤d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ] (x : Ambient d) :
    newtonianPotential d μ x=∫⁻ t in Ioi (0 : ℝ),ENNReal.ofReal (density d μ t x) := by
  have hm : Measurable (fun p : Ambient d × ℝ => ENNReal.ofReal (kernel d p.2 (x-p.1))) := by
    unfold kernel
    fun_prop
  unfold newtonianPotential
  simp_rw [newtonianKernel_eq_lintegral_heat d hd x]
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ),∫⁻ y,ENNReal.ofReal (kernel d t (x-y)) ∂μ :=
      lintegral_lintegral_swap hm.aemeasurable
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (ofReal_integral_eq_lintegral_ofReal (kernel_integrable_finite_measure d μ ht x)
        (ae_of_all _ (fun y => (kernel_pos d ht (x-y)).le))).symm

theorem regularizedPotential_antitone (d : ℕ) (μ : Measure (Ambient d)) (x : Ambient d) :
    Antitone (fun τ => regularizedPotential d μ τ x) := by
  intro τ σ hτσ
  exact lintegral_mono_set (fun t ht => lt_of_le_of_lt hτσ ht)

theorem regularizedPotential_le (d : ℕ) (hd : 3≤d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ] {τ : ℝ} (hτ : 0≤τ) (x : Ambient d) :
    regularizedPotential d μ τ x≤newtonianPotential d μ x := by
  rw [newtonianPotential_eq_lintegral_heat d hd μ x]
  exact lintegral_mono_set (fun t ht => lt_of_le_of_lt hτ ht)

theorem regularizedPotential_ne_top (d : ℕ) (hd : 3≤d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ] {τ : ℝ} (hτ : 0≤τ) (x : Ambient d)
    (hU : newtonianPotential d μ x≠∞) : regularizedPotential d μ τ x≠∞ :=
  ne_top_of_le_ne_top hU (regularizedPotential_le d hd μ hτ x)


/-- Actual positive-time tails increase to the full extended potential as
positive times decrease to zero, including infinite potentials at atoms. -/
theorem regularizedPotential_tendsto (d : ℕ) (hd : 3≤d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ] (x : Ambient d) :
    Tendsto (fun n : ℕ => regularizedPotential d μ (1/((n : ℝ)+1)) x) atTop
      (𝓝 (newtonianPotential d μ x)) := by
  let τ : ℕ → ℝ := fun n => 1/((n : ℝ)+1)
  let σ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (density d μ t x)
  let fn : ℕ → ℝ → ℝ≥0∞ := fun n => (Ioi (τ n)).indicator F
  have hτpos (n : ℕ) : 0<τ n := by dsimp [τ];positivity
  have hτanti : Antitone τ := by
    intro n m hnm
    apply one_div_le_one_div_of_le (by positivity : 0<(n : ℝ)+1)
    exact_mod_cast Nat.add_le_add_right hnm 1
  have hτlim : Tendsto τ atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hm : Measurable (fun p : ℝ × Ambient d => kernel d p.1 (x-p.2)) := by
    unfold kernel
    fun_prop
  have hF : Measurable F :=
    hm.stronglyMeasurable.integral_prod_right'.measurable.ennreal_ofReal
  have hfn (n : ℕ) : AEMeasurable (fn n) σ := (hF.indicator measurableSet_Ioi).aemeasurable
  have hmono (t : ℝ) : Monotone (fun n => fn n t) := by
    intro n m hnm
    by_cases hn : τ n<t
    · have hmt : τ m<t := lt_of_le_of_lt (hτanti hnm) hn
      simp [fn,hn,hmt]
    · simp [fn,hn]
  have hpoint : ∀ᵐ t ∂σ,Tendsto (fun n => fn n t) atTop (𝓝 (F t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hevent : ∀ᶠ n in atTop,τ n<t := hτlim.eventually (gt_mem_nhds ht)
    apply tendsto_const_nhds.congr'
    filter_upwards [hevent] with n hn
    simp [fn,hn]
  have heq (n : ℕ) : (∫⁻ t,fn n t ∂σ)=regularizedPotential d μ (τ n) x := by
    have hsub : Ioi (τ n)⊆Ioi (0 : ℝ) := fun t ht => lt_of_le_of_lt (hτpos n).le ht
    dsimp [fn,σ,regularizedPotential]
    rw [lintegral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr hsub]
  have hlim := lintegral_tendsto_of_tendsto_of_monotone hfn (ae_of_all σ hmono) hpoint
  simp_rw [heq] at hlim
  have htotal : (∫⁻ t,F t ∂σ)=newtonianPotential d μ x :=
    (newtonianPotential_eq_lintegral_heat d hd μ x).symm
  rw [htotal] at hlim
  exact hlim


end HarmonicMeasure.Heat
