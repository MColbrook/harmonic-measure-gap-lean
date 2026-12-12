module

public import HarmonicMeasure.CouplingNormalization
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section


/-! Passage from the proved actual near/far coupling budgets to the sharp
energy limsup. This analytic limit helper states its eventual budgets
explicitly; the geometric specialization derives them uniformly before
all finite alphabet sizes. -/
noncomputable section
open Filter Set Function MeasureTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

 theorem coupling_energy_limsup_le (μ : Measure X) [IsFiniteMeasure μ]
    (q : ℕ) (hq : 0 < q) (hE : rieszEnergy q μ≠∞)
    (C mass : ℕ → ENNReal) (hmass : Tendsto mass atTop (𝓝 1))
    (hbudget : ∀ a : ℝ,0 < a → ∀ ε : ℝ,0 < ε → ∀ᶠ n in atTop,
      C n ≤ ((6 : ENNReal)^q*localRieszEnergy q μ (a/2)+
        rieszEnergy q μ+ENNReal.ofReal ε*(μ univ)^2)/(mass n)^2) :
    limsup C atTop ≤ rieszEnergy q μ := by
  have hmass2 : Tendsto (fun n => (mass n)^2) atTop (𝓝 (1 : ENNReal)) := by
    simpa only [one_pow,Function.comp_def] using (ENNReal.continuous_pow 2).tendsto 1 |>.comp hmass
  have hBound (a : ℝ) (ha : 0 < a) (ε : ℝ) (hε : 0 < ε) :
      limsup C atTop ≤ (6 : ENNReal)^q*localRieszEnergy q μ (a/2)+
        rieszEnergy q μ+ENNReal.ofReal ε*(μ univ)^2 := by
    have ht := ENNReal.Tendsto.const_div (a := (6 : ENNReal)^q*localRieszEnergy q μ (a/2)+
      rieszEnergy q μ+ENNReal.ofReal ε*(μ univ)^2) hmass2 (Or.inl ENNReal.one_ne_top)
    have hb := limsup_le_limsup (hbudget a ha ε hε)
    simpa only [div_one,ht.limsup_eq] using hb
  have hhalf : Tendsto (fun a : ℝ => a/2) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    have h : Tendsto (fun a : ℝ => a/2) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa only [id_eq,zero_div] using (continuous_id.div_const (2 : ℝ)).tendsto (0 : ℝ)
    exact h.mono_left inf_le_left
  have htail := (localRieszEnergy_tendsto_zero q hq μ hE).comp hhalf
  have hc : (6 : ENNReal)^q≠∞ := by finiteness
  have hm : (μ univ)^2≠∞ := by finiteness
  have hfirst := ENNReal.Tendsto.const_mul (a := (6 : ENNReal)^q) htail (Or.inr hc)
  have hepsilon0 : Tendsto ENNReal.ofReal (𝓝 (0 : ℝ)) (𝓝 (0 : ENNReal)) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.tendsto (0 : ℝ)
  have hepsilon : Tendsto (fun a : ℝ => ENNReal.ofReal a) (𝓝[>] 0) (𝓝 (0 : ENNReal)) :=
    hepsilon0.mono_left inf_le_left
  have hlast := ENNReal.Tendsto.mul_const (b := (μ univ)^2) hepsilon (Or.inr hm)
  have ht : Tendsto (fun a : ℝ => (6 : ENNReal)^q*localRieszEnergy q μ (a/2)+
      rieszEnergy q μ+ENNReal.ofReal a*(μ univ)^2) (𝓝[>] 0) (𝓝 (rieszEnergy q μ)) := by
    simpa only [Function.comp_def,mul_zero,zero_mul,zero_add,add_zero] using
      (hfirst.add tendsto_const_nhds).add hlast
  have hpos : ∀ᶠ a : ℝ in 𝓝[>] 0,0 < a := self_mem_nhdsWithin
  exact ge_of_tendsto ht (hpos.mono (fun a ha => hBound a ha a ha))

end HarmonicMeasure.Approximation
