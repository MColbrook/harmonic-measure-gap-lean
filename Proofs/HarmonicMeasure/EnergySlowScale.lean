module

public import HarmonicMeasure.EnergyTail
public import HarmonicMeasure.SlowScales

@[expose] public section


/-! Slowly growing positive scales are constructed from the actual finite
Riesz-energy tail, not from an assumed tail-decay or scale-choice conclusion.
The output retains all three manuscript requirements and both log bases. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Potential
variable {α : Type*} [MetricSpace α] [MeasurableSpace α] [BorelSpace α]
  [SecondCountableTopology α]

theorem localRieszEnergy_le (q : ℕ) (μ : Measure α) (r : ℝ) :
    localRieszEnergy q μ r≤rieszEnergy q μ :=
  lintegral_mono' Measure.restrict_le_self le_rfl

theorem localRieszEnergy_toReal_tendsto_zero (q : ℕ) (hq : 0<q) (μ : Measure α)
    (hE : rieszEnergy q μ≠∞) :
    Tendsto (fun r : ℝ => (localRieszEnergy q μ r).toReal) (𝓝 0) (𝓝 0) := by
  have h := (ENNReal.continuousAt_toReal (x := 0) (by simp)).tendsto.comp
    (localRieszEnergy_tendsto_zero q hq μ hE)
  simpa only [Function.comp_def,ENNReal.toReal_zero] using h

theorem exists_slow_scales_of_finite_energy (q : ℕ) (hq : 0<q) (μ : Measure α)
    (hE : rieszEnergy q μ≠∞) (k w : ℕ → ℝ)
    (hk : Tendsto k atTop (𝓝 0)) (hw : Tendsto w atTop atTop) :
    ∃ L : ℕ → NNReal,(∀ n,1≤L n) ∧ Monotone L ∧
      Tendsto (fun n => (L n : ℝ)) atTop atTop ∧
      Tendsto (fun n => (L n : ℝ≥0∞)^q*localRieszEnergy q μ (k n)) atTop (𝓝 0) ∧
      Tendsto (fun n => w n/(L n : ℝ)^q) atTop atTop ∧
      Tendsto (fun n => Real.log (L n : ℝ)/(n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n => (Real.log (L n : ℝ)/Real.log 2)/(n : ℝ)) atTop (𝓝 0) := by
  obtain ⟨L,hL1,hLm,hL,hprod,hquot,hlog,hlogTwo⟩ :=
    exists_monotone_slow_scales q hq (fun n => (localRieszEnergy q μ (k n)).toReal) w
      (fun _ => ENNReal.toReal_nonneg) ((localRieszEnergy_toReal_tendsto_zero q hq μ hE).comp hk) hw
  let Λ : ℕ → NNReal := fun n => ⟨L n,zero_le_one.trans (hL1 n)⟩
  have hTfin (n : ℕ) : localRieszEnergy q μ (k n)≠∞ :=
    ne_top_of_le_ne_top hE (localRieszEnergy_le q μ (k n))
  have hENN (n : ℕ) : ENNReal.ofReal ((L n)^q*(localRieszEnergy q μ (k n)).toReal)=
      (Λ n : ℝ≥0∞)^q*localRieszEnergy q μ (k n) := by
    have hp : (Λ n : ℝ≥0∞)^q*localRieszEnergy q μ (k n)≠∞ :=
      ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) (hTfin n)
    have heq : ((Λ n : ℝ≥0∞)^q*localRieszEnergy q μ (k n)).toReal=
        (L n)^q*(localRieszEnergy q μ (k n)).toReal := by
      rw [ENNReal.toReal_mul,ENNReal.toReal_pow]
      congr 2
    rw [←heq,ENNReal.ofReal_toReal hp]
  have hprodENN : Tendsto (fun n => (Λ n : ℝ≥0∞)^q*localRieszEnergy q μ (k n)) atTop (𝓝 0) := by
    have hp := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hprod
    change Tendsto (fun n => ENNReal.ofReal ((L n)^q*(localRieszEnergy q μ (k n)).toReal))
      atTop (𝓝 (ENNReal.ofReal 0)) at hp
    have hf : (fun n => ENNReal.ofReal ((L n)^q*(localRieszEnergy q μ (k n)).toReal))=
        (fun n => (Λ n : ℝ≥0∞)^q*localRieszEnergy q μ (k n)) := funext hENN
    rw [hf] at hp
    simpa only [ENNReal.ofReal_zero] using hp
  refine ⟨Λ,?_,?_,hL,hprodENN,hquot,hlog,hlogTwo⟩
  · intro n
    exact_mod_cast hL1 n
  · intro n m hnm
    exact_mod_cast hLm hnm

end HarmonicMeasure.Potential
