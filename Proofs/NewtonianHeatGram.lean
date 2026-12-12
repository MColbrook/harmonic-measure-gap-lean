module

public import NewtonianMixedEnergy
public import HeatOperator

@[expose] public section


/-! An actual heat Gram representation of normalized Newtonian mixed energy.
All changes in integration order are Tonelli changes for the literal positive
kernels. Finite source measures may have atoms and infinite energy; no
finiteness of their potentials or energies is used for these identities. -/

noncomputable section
open Set Filter MeasureTheory
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ENNReal

namespace HarmonicMeasure.Heat

theorem lintegral_density_source_eq_gram (d : ℕ)
    (μ ν : Measure (Ambient d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {t : ℝ} (ht : 0 < t) :
    (∫⁻ x, ENNReal.ofReal (density d ν t x) ∂μ) =
      ∫⁻ z, ENNReal.ofReal (density d μ (t / 2) z) *
        ENNReal.ofReal (density d ν (t / 2) z) := by
  have hh : 0 < t / 2 := by positivity
  have hdens : Measurable (fun z : Ambient d => ENNReal.ofReal (density d ν (t / 2) z)) :=
    ((density_joint_measurable d ν).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hm : Measurable (fun p : Ambient d × Ambient d =>
      ENNReal.ofReal (kernel d (t / 2) (p.1 - p.2)) *
        ENNReal.ofReal (density d ν (t / 2) p.2)) := by
    have hk : Measurable (fun p : Ambient d × Ambient d =>
        ENNReal.ofReal (kernel d (t / 2) (p.1 - p.2))) := by unfold kernel; fun_prop
    exact hk.mul (hdens.comp measurable_snd)
  have hsemi (x : Ambient d) : ENNReal.ofReal (density d ν t x) =
      heatOperator d (t / 2) (fun z => ENNReal.ofReal (density d ν (t / 2) z)) x := by
    have h := heatOperator_density d ν hh hh x
    rw [show t / 2 + t / 2 = t by ring] at h
    exact h.symm
  simp_rw [hsemi, heatOperator]
  calc
    _ = ∫⁻ z, ∫⁻ x, ENNReal.ofReal (kernel d (t / 2) (x - z)) *
        ENNReal.ofReal (density d ν (t / 2) z) ∂μ := lintegral_lintegral_swap hm.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro z
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      congr 1
      rw [ofReal_density d μ hh]
      apply lintegral_congr
      intro x
      exact congrArg ENNReal.ofReal (kernel_sub_comm d (t / 2) x z)

theorem newtonianMixedEnergy_eq_heat_gram (d : ℕ) (hd : 3 ≤ d)
    (μ ν : Measure (Ambient d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    newtonianMixedEnergy d μ ν = ∫⁻ t in Ioi (0 : ℝ),
      ∫⁻ z, ENNReal.ofReal (density d μ (t / 2) z) *
        ENNReal.ofReal (density d ν (t / 2) z) := by
  have hm : Measurable (fun p : Ambient d × ℝ => ENNReal.ofReal (density d ν p.2 p.1)) :=
    ((density_joint_measurable d ν).comp (measurable_snd.prodMk measurable_fst)).ennreal_ofReal
  unfold newtonianMixedEnergy
  simp_rw [newtonianPotential_eq_lintegral_heat d hd ν]
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, ENNReal.ofReal (density d ν t x) ∂μ :=
      lintegral_lintegral_swap hm.aemeasurable
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact lintegral_density_source_eq_gram d μ ν ht


end HarmonicMeasure.Heat
