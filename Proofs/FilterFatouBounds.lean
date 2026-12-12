module

public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section


/-! Filter Fatou bounds, stated as eventual real inequalities. This avoids
conditional-completeness defaults for an unbounded real-valued liminf.
The measure-theoretic Fatou step is Mathlib's kernel-checked theorem. -/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal
namespace HarmonicMeasure.Analytic

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {l : Filter ι} [l.IsCountablyGenerated] [NeBot l]

theorem lintegral_liminf_le_of_eventually_aemeasurable (F : ι → α → ℝ≥0∞)
    (hm : ∀ᶠ i in l,AEMeasurable (F i) μ) :
    (∫⁻ x,liminf (fun i => F i x) l ∂μ)≤liminf (fun i => ∫⁻ x,F i x ∂μ) l := by
  classical
  let G : ι → α → ℝ≥0∞ := fun i => if AEMeasurable (F i) μ then F i else 0
  have hG (i : ι) : AEMeasurable (G i) μ := by
    dsimp [G]
    split_ifs with h
    · exact h
    · exact aemeasurable_const
  have hEq : ∀ᶠ i in l,G i=F i := hm.mono fun i hi => by simp only [G,if_pos hi]
  have hpoint (x : α) : liminf (fun i => G i x) l=liminf (fun i => F i x) l :=
    liminf_congr (hEq.mono fun i hi => congrFun hi x)
  have hint : liminf (fun i => ∫⁻ x,G i x ∂μ) l=liminf (fun i => ∫⁻ x,F i x ∂μ) l :=
    liminf_congr (hEq.mono fun i hi => by rw [hi])
  simpa only [hpoint,hint] using lintegral_liminf_le' (u := l) hG

theorem ofReal_le_liminf_of_eventually_lower {F : ι → ℝ≥0∞} {p : ℝ}
    (h : ∀ ε : ℝ,0<ε → ∀ᶠ i in l,ENNReal.ofReal (p-ε)≤F i) :
    ENNReal.ofReal p≤liminf F l := by
  have ht : Tendsto (fun ε : ℝ => ENNReal.ofReal (p-ε)) (𝓝[>] (0 : ℝ))
      (𝓝 (ENNReal.ofReal p)) := by
    have hzero : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_id'.mpr nhdsWithin_le_nhds
    have hh : Tendsto (fun ε : ℝ => p-ε) (𝓝[>] (0 : ℝ)) (𝓝 p) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := p)).sub hzero
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hh
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact le_liminf_of_le (by isBoundedDefault) (h ε hε)

theorem eventually_real_integral_lower_of_lintegral_liminf {F : ι → α → ℝ} {a : ℝ}
    (hi : ∀ᶠ i in l,Integrable (F i) μ)
    (hn : ∀ᶠ i in l,∀ᵐ x ∂μ,0≤F i x)
    (hlower : ENNReal.ofReal a≤liminf (fun i => ∫⁻ x,ENNReal.ofReal (F i x) ∂μ) l) :
    ∀ ε : ℝ,0<ε → ∀ᶠ i in l,a-ε≤∫ x,F i x ∂μ := by
  intro ε hε
  by_cases ha : a-ε≤0
  · filter_upwards [hi,hn] with i _ hni
    exact ha.trans (integral_nonneg_of_ae hni)
  · have hpos : 0<a-ε := lt_of_not_ge ha
    have hlt : ENNReal.ofReal (a-ε)<ENNReal.ofReal a := by
      apply (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top).mp
      rw [ENNReal.toReal_ofReal hpos.le,ENNReal.toReal_ofReal (by linarith : 0≤a)]
      linarith
    have he := eventually_lt_of_lt_liminf (hlt.trans_le hlower)
    filter_upwards [hi,hn,he] with i hii hni hei
    rw [←ofReal_integral_eq_lintegral_ofReal hii hni] at hei
    exact ((ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hni)).mp hei.le)

theorem fatou_eventually_real_integral_lower {F : ι → α → ℝ} {G : α → ℝ≥0∞} {a : ℝ}
    (hi : ∀ᶠ i in l,Integrable (F i) μ)
    (hn : ∀ᶠ i in l,∀ᵐ x ∂μ,0≤F i x)
    (hp : ∀ᵐ x ∂μ,G x≤liminf (fun i => ENNReal.ofReal (F i x)) l)
    (ha : ENNReal.ofReal a≤∫⁻ x,G x ∂μ) :
    ∀ ε : ℝ,0<ε → ∀ᶠ i in l,a-ε≤∫ x,F i x ∂μ := by
  have hm : ∀ᶠ i in l,AEMeasurable (fun x => ENNReal.ofReal (F i x)) μ :=
    hi.mono fun i hii => hii.aemeasurable.ennreal_ofReal
  apply eventually_real_integral_lower_of_lintegral_liminf hi hn
  exact ha.trans ((lintegral_mono_ae hp).trans
    (lintegral_liminf_le_of_eventually_aemeasurable _ hm))

theorem fatou_eventually_integral_of_pointwise_lower {F : ι → α → ℝ} {G : α → ℝ}
    (hi : ∀ᶠ i in l,Integrable (F i) μ)
    (hn : ∀ᶠ i in l,∀ᵐ x ∂μ,0≤F i x)
    (hG : Integrable G μ) (hGn : ∀ᵐ x ∂μ,0≤G x)
    (hp : ∀ᵐ x ∂μ,∀ ε : ℝ,0<ε → ∀ᶠ i in l,G x-ε≤F i x) :
    ∀ ε : ℝ,0<ε → ∀ᶠ i in l,(∫ x,G x ∂μ)-ε≤∫ x,F i x ∂μ := by
  apply fatou_eventually_real_integral_lower hi hn
    (G := fun x => ENNReal.ofReal (G x))
  · filter_upwards [hp] with x hx
    apply ofReal_le_liminf_of_eventually_lower
    intro ε hε
    exact (hx ε hε).mono fun i hi => ENNReal.ofReal_le_ofReal hi
  · rw [ofReal_integral_eq_lintegral_ofReal hG hGn]

theorem reverse_fatou_eventually_integral_upper [IsFiniteMeasure μ]
    {F : ι → α → ℝ} {G : α → ℝ} {C : ℝ}
    (hi : ∀ᶠ i in l,Integrable (F i) μ)
    (hupper : ∀ᶠ i in l,∀ᵐ x ∂μ,F i x≤C)
    (hG : Integrable G μ) (hGC : ∀ᵐ x ∂μ,G x≤C)
    (hp : ∀ᵐ x ∂μ,∀ ε : ℝ,0<ε → ∀ᶠ i in l,F i x≤G x+ε) :
    ∀ ε : ℝ,0<ε → ∀ᶠ i in l,(∫ x,F i x ∂μ)≤(∫ x,G x ∂μ)+ε := by
  have hHi : ∀ᶠ i in l,Integrable (fun x => C-F i x) μ :=
    hi.mono fun i hii => (integrable_const C).sub hii
  have hHn : ∀ᶠ i in l,∀ᵐ x ∂μ,0≤C-F i x :=
    hupper.mono fun i hii => hii.mono fun x hx => sub_nonneg.mpr hx
  have hHG : Integrable (fun x => C-G x) μ := (integrable_const C).sub hG
  have hHGn : ∀ᵐ x ∂μ,0≤C-G x := hGC.mono fun x hx => sub_nonneg.mpr hx
  have hHp : ∀ᵐ x ∂μ,∀ ε : ℝ,0<ε → ∀ᶠ i in l,(C-G x)-ε≤C-F i x := by
    filter_upwards [hp] with x hx
    intro ε hε
    exact (hx ε hε).mono fun i hi => by linarith
  have h := fatou_eventually_integral_of_pointwise_lower hHi hHn hHG hHGn hHp
  intro ε hε
  filter_upwards [hi,h ε hε] with i hii hh
  rw [integral_sub (integrable_const C) hG,integral_sub (integrable_const C) hii] at hh
  linarith


end HarmonicMeasure.Analytic
