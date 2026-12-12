module

public import BrownianSeparatedHarmonic
public import ClosedHitApproximation
public import BrownianHitMass

@[expose] public section


/-! Actual Brownian hitting probability equals the actual canonical
capacitary potential. Finite-horizon stopped harmonicity is applied outside
literal closed source neighbourhoods. Compact-path continuity gives their
decreasing hitting-event limit at fixed horizon; only afterward is the
horizon sent to infinity using the proved heat-tail decay. The opposite
comparison uses the genuine finite-energy hitting law and polar contact.
-/

noncomputable section
open Set Filter MeasureTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ENNReal NNReal

namespace HarmonicMeasure.Heat

theorem integrable_bounded_newtonian_comp {Ω : Type*} [MeasurableSpace Ω]
    (d : ℕ) (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (hU : ∀ z, newtonianPotential d μ z ≤ 1) (Q : Measure Ω) [IsFiniteMeasure Q]
    (Z : Ω → Ambient d) (hZ : Measurable Z) :
    Integrable (fun omega => (newtonianPotential d μ (Z omega)).toReal) Q := by
  apply Integrable.of_bound
    (((newtonianPotential_measurable d μ).ennreal_toReal.comp hZ).aestronglyMeasurable) 1
  exact ae_of_all _ fun omega => by
    change ‖(newtonianPotential d μ (Z omega)).toReal‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤)
      (hU (Z omega))

theorem integral_newtonian_brownian_eval_eq_tail (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (hU : ∀ z, newtonianPotential d μ z ≤ 1) {T : ℝ≥0} (hT : 0 < T) (x : Ambient d) :
    (∫ omega, (newtonianPotential d μ (omega T)).toReal
      ∂MarkovProcess.brownianMotionE x) =
      (regularizedPotential d μ ((T : ℝ) / 2) x).toReal := by
  have hEval := MarkovProcess.ContinuousPath.measurable_coordinateProcess (alpha := Ambient d) T
  have hF := (newtonianPotential_measurable d μ).ennreal_toReal.stronglyMeasurable
  calc
    _ = ∫ z, (newtonianPotential d μ z).toReal
        ∂(MarkovProcess.brownianMotionE x).map (fun omega => omega T) :=
      (integral_map hEval.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ z, (newtonianPotential d μ z).toReal ∂MarkovProcess.heatMeasure x T := by
      rw [MarkovProcess.brownianMotionE_map_eval T x]
    _ = realHeat d ((T : ℝ) / 2) (fun z => (newtonianPotential d μ z).toReal) x :=
      integral_heatMeasure_eq_realHeat d hT x _
    _ = _ := (regularizedPotential_toReal_eq_integral d hd μ hU
      (div_pos (NNReal.coe_pos.mpr hT) (by norm_num)) x).symm

theorem newtonian_le_neighbourhood_hit_by_time (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    (hU : ∀ z, newtonianPotential d μ z ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    {T : ℝ≥0} (hT : 0 < T) (x : Ambient d) :
    (newtonianPotential d μ x).toReal ≤
      (MarkovProcess.brownianMotionE x
        (MarkovProcess.ContinuousPath.hitsSetBy T (cthickening δ K))).toReal +
        (regularizedPotential d μ ((T : ℝ) / 2) x).toReal := by
  let U := (cthickening δ K)ᶜ
  have hOpen : IsOpen U := isClosed_cthickening.isOpen_compl
  let Q := MarkovProcess.brownianMotionE x
  let A : Set (MarkovProcess.ContinuousPath (Ambient d)) :=
    {omega | MarkovProcess.ContinuousPath.exitTime U omega ≤ (T : ℝ≥0∞)}
  have hAm : MeasurableSet A := measurableSet_le
    (MarkovProcess.ContinuousPath.measurable_exitTime U hOpen) measurable_const
  have hAeq : A = MarkovProcess.ContinuousPath.hitsSetBy T (cthickening δ K) := by
    ext omega
    change MarkovProcess.ContinuousPath.exitTime U omega ≤ (T : ℝ≥0∞) ↔ _
    simpa only [U, compl_compl] using
      MarkovProcess.ContinuousPath.exitTime_le_iff_mem_hitsSetBy U hOpen T omega
  have hsep (z : Ambient d) (hz : z ∈ U) (y : Ambient d) (hy : y ∈ K) : δ ≤ ‖z - y‖ := by
    by_contra hn
    apply hz
    exact mem_cthickening_of_dist_le z y δ K hy
      (by simpa only [dist_eq_norm] using (lt_of_not_ge hn).le)
  have hStop := brownian_stopped_newtonian_of_separated d hd μ K hK hμ hU hδ U hOpen hsep T x
  have hEval := MarkovProcess.ContinuousPath.measurable_eval_stoppingTime_borel
    (MarkovProcess.ContinuousPath.exitTimeTrunc U T)
    (MarkovProcess.ContinuousPath.isStoppingTime_exitTimeTrunc U hOpen T)
  have hStopInt := integrable_bounded_newtonian_comp d μ hU Q _ hEval
  have hTimeInt := integrable_bounded_newtonian_comp d μ hU Q (fun omega => omega T)
    (MarkovProcess.ContinuousPath.measurable_coordinateProcess (alpha := Ambient d) T)
  have hIndInt : Integrable (A.indicator (fun _ => (1 : ℝ))) Q := (integrable_const 1).indicator hAm
  have hPoint (omega : MarkovProcess.ContinuousPath (Ambient d)) :
      (newtonianPotential d μ (omega (MarkovProcess.ContinuousPath.exitTimeTrunc U T omega))).toReal ≤
      A.indicator (fun _ => (1 : ℝ)) omega + (newtonianPotential d μ (omega T)).toReal := by
    by_cases h : omega ∈ A
    · rw [indicator_of_mem h]
      have hb : (newtonianPotential d μ
          (omega (MarkovProcess.ContinuousPath.exitTimeTrunc U T omega))).toReal ≤ 1 := by
        simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤)
          (hU (omega (MarkovProcess.ContinuousPath.exitTimeTrunc U T omega)))
      linarith [ENNReal.toReal_nonneg (a := newtonianPotential d μ (omega T))]
    · have hnot : ¬MarkovProcess.ContinuousPath.exitTime U omega ≤ (T : ℝ≥0∞) := h
      have hs : MarkovProcess.ContinuousPath.exitTimeTrunc U T omega = T := by
        apply ENNReal.coe_injective
        rw [MarkovProcess.ContinuousPath.coe_exitTimeTrunc_ennreal,
          min_eq_right (le_of_lt (lt_of_not_ge hnot))]
      rw [indicator_of_notMem h, hs, zero_add]
  have hb := integral_mono_ae hStopInt (hIndInt.add hTimeInt) (ae_of_all _ hPoint)
  simp only [Pi.add_apply] at hb
  rw [integral_add hIndInt hTimeInt, integral_indicator_const (1 : ℝ) hAm] at hb
  simp only [smul_eq_mul, mul_one] at hb
  change (∫ omega, (newtonianPotential d μ
    (omega (MarkovProcess.ContinuousPath.exitTimeTrunc U T omega))).toReal ∂Q) ≤
      Q.real A + (∫ omega, (newtonianPotential d μ (omega T)).toReal ∂Q) at hb
  rw [hStop, integral_newtonian_brownian_eval_eq_tail d hd μ hU hT x] at hb
  simpa only [Q, Measure.real_def, hAeq] using hb

theorem newtonian_le_hit_by_time (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    (hU : ∀ z, newtonianPotential d μ z ≤ 1)
    {T : ℝ≥0} (hT : 0 < T) (x : Ambient d) :
    (newtonianPotential d μ x).toReal ≤
      (MarkovProcess.brownianMotionE x (MarkovProcess.ContinuousPath.hitsSetBy T K)).toReal +
        (regularizedPotential d μ ((T : ℝ) / 2) x).toReal := by
  have hh := HarmonicMeasure.Markov.measure_hitsSetBy_cthickening_tendsto
    (MarkovProcess.brownianMotionE x) K hK.isClosed T
  have hr := (ENNReal.continuousAt_toReal (measure_ne_top (MarkovProcess.brownianMotionE x) _)).tendsto.comp hh
  have hlim := hr.add_const (regularizedPotential d μ ((T : ℝ) / 2) x).toReal
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall fun n =>
    newtonian_le_neighbourhood_hit_by_time d hd μ K hK hμ hU (by positivity) hT x)

theorem hit_by_time_measure_le_exitLaw_mass (d : ℕ) (K : Set (Ambient d)) (hK : IsClosed K)
    (T : ℝ≥0) (x : Ambient d) :
    MarkovProcess.brownianMotionE x (MarkovProcess.ContinuousPath.hitsSetBy T K) ≤
      brownianExitLaw d Kᶜ hK.isOpen_compl x univ := by
  rw [brownianExitLaw, MarkovProcess.SubMarkovKernelSemigroup.IsConservative.exitLaw_apply_univ]
  apply measure_mono
  intro omega homega
  have hh : MarkovProcess.ContinuousPath.exitTime Kᶜ omega ≤ (T : ℝ≥0∞) := by
    apply (MarkovProcess.ContinuousPath.exitTime_le_iff_mem_hitsSetBy Kᶜ hK.isOpen_compl T omega).mpr
    simpa only [compl_compl] using homega
  exact lt_of_le_of_lt hh ENNReal.coe_lt_top

theorem newtonian_le_brownianExitLaw_mass (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    (hU : ∀ z, newtonianPotential d μ z ≤ 1) (x : Ambient d) :
    newtonianPotential d μ x ≤ brownianExitLaw d Kᶜ hK.isClosed.isOpen_compl x univ := by
  let ν := brownianExitLaw d Kᶜ hK.isClosed.isOpen_compl x
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro b
    obtain ⟨N, hN⟩ := exists_nat_ge b
    filter_upwards [eventually_ge_atTop N] with n hnm
    have hcast : (N : ℝ) ≤ n := by exact_mod_cast hnm
    linarith
  have htail := (regularizedPotential_toReal_tendsto_atTop d hd μ K hK hμ x).comp hn
  have hlim := (tendsto_const_nhds (x := (ν univ).toReal)).add htail
  have hb (n : ℕ) : (newtonianPotential d μ x).toReal ≤
      (ν univ).toReal + (regularizedPotential d μ ((n : ℝ) + 1) x).toReal := by
    let T : ℝ≥0 := 2 * ((n : ℝ≥0) + 1)
    have hT : 0 < T := by dsimp [T]; positivity
    have hh := newtonian_le_hit_by_time d hd μ K hK hμ hU hT x
    have hm := ENNReal.toReal_mono (measure_ne_top ν univ)
      (hit_by_time_measure_le_exitLaw_mass d K hK.isClosed T x)
    have he : (T : ℝ) / 2 = (n : ℝ) + 1 := by dsimp [T]; push_cast; ring
    rw [he] at hh
    exact hh.trans (add_le_add hm le_rfl)
  have hreal : (newtonianPotential d μ x).toReal ≤ (ν univ).toReal := by
    simpa only [add_zero] using le_of_tendsto_of_tendsto tendsto_const_nhds hlim
      (Eventually.of_forall hb)
  exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top (by simp) (hU x))
    (measure_ne_top ν univ)).mp hreal

theorem brownianExitLaw_mass_eq_canonical_potential (d : ℕ) (hd : 3 ≤ d)
    (K : Set (Ambient d)) (hK : IsCompact K) {x : Ambient d} (hx : x ∉ K) :
    brownianExitLaw d Kᶜ hK.isClosed.isOpen_compl x univ =
      newtonianPotential d (canonicalCapacitaryMeasure d hd K hK) x := by
  obtain ⟨g, hfinite, _hregular, hs, _hmassEnergy, _hmass, _hmassVar, hU, _hdata⟩ :=
    canonicalCapacitaryMeasure_source_data d hd K hK
  let _ : IsFiniteMeasure (canonicalCapacitaryMeasure d hd K hK) := hfinite
  exact le_antisymm (brownianExitLaw_mass_le_canonical_potential d hd K hK hx)
    (newtonian_le_brownianExitLaw_mass d hd _ K hK hs hU x)


end HarmonicMeasure.Heat
