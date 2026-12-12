module

public import HeatVacancyEstimates

@[expose] public section


/-! Literal short-time integration at potential contact points. The
extended time partition proves the real integrability before conversion. -/
noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ENNReal
namespace HarmonicMeasure.Heat

theorem density_nonneg (d : ℕ) (μ : Measure (Ambient d)) {t : ℝ} (ht : 0<t) (x : Ambient d) :
    0≤density d μ t x := integral_nonneg (fun y => (kernel_pos d ht (x-y)).le)

theorem newtonianPotential_time_split (d : ℕ) (hd : 3≤d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ] {t : ℝ} (ht : 0≤t) (x : Ambient d) :
    newtonianPotential d μ x=
      (∫⁻ b in Ioc (0 : ℝ) t,ENNReal.ofReal (density d μ b x))+regularizedPotential d μ t x := by
  have hunion : Ioc (0 : ℝ) t∪Ioi t=Ioi (0 : ℝ) := by
    ext b
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (⟨h0,_⟩|h1)
      · exact h0
      · exact lt_of_le_of_lt ht h1
    · intro h0
      by_cases hbt : b≤t
      · exact Or.inl ⟨h0,hbt⟩
      · exact Or.inr (lt_of_not_ge hbt)
  have hdis : Disjoint (Ioc (0 : ℝ) t) (Ioi t) := by
    apply Set.disjoint_left.mpr
    intro b hb hc
    exact not_lt_of_ge hb.2 hc
  rw [newtonianPotential_eq_lintegral_heat d hd μ x,←hunion,lintegral_union measurableSet_Ioi hdis]
  rfl

theorem density_short_time_integrable (d : ℕ) (hd : 3≤d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ] {t : ℝ} (ht : 0≤t) (x : Ambient d)
    (hU : newtonianPotential d μ x≠∞) :
    IntegrableOn (fun b => density d μ b x) (Ioc (0 : ℝ) t) := by
  have hm : AEStronglyMeasurable (fun b => density d μ b x) (volume.restrict (Ioc (0 : ℝ) t)) :=
    ((density_joint_measurable d μ).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hn : ∀ᵐ b ∂volume.restrict (Ioc (0 : ℝ) t),0≤density d μ b x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with b hb
    exact density_nonneg d μ hb.1 x
  apply (lintegral_ofReal_ne_top_iff_integrable hm hn).mp
  apply ne_top_of_le_ne_top hU
  rw [newtonianPotential_eq_lintegral_heat d hd μ x]
  exact lintegral_mono_set (fun b hb => hb.1)

theorem vacancy_eq_short_time_integral_at_contact (d : ℕ) (hd : 3≤d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ] {t : ℝ} (ht : 0≤t) (x : Ambient d)
    (hcontact : newtonianPotential d μ x=1) :
    vacancy d μ t x=∫ b in Ioc (0 : ℝ) t,density d μ b x := by
  have hU : newtonianPotential d μ x≠∞ := by rw [hcontact];simp
  have hI := density_short_time_integrable d hd μ ht x hU
  have hn : ∀ᵐ b ∂volume.restrict (Ioc (0 : ℝ) t),0≤density d μ b x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with b hb
    exact density_nonneg d μ hb.1 x
  have hs := newtonianPotential_time_split d hd μ ht x
  rw [hcontact,←ofReal_integral_eq_lintegral_ofReal hI hn] at hs
  have htail := regularizedPotential_ne_top d hd μ ht x hU
  have hr := congrArg ENNReal.toReal hs
  rw [ENNReal.toReal_one,ENNReal.toReal_add ENNReal.ofReal_ne_top htail,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hn)] at hr
  unfold vacancy
  linarith

end HarmonicMeasure.Heat
