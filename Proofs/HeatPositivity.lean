module

public import HeatOperator
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

@[expose] public section


/-! Strict positivity of the paper's actual heat vacancy. A positive source
removes positive mass from the time integral on (0,t), so the remaining tail
is strictly below the full potential. No analyticity or strict potential
bound is assumed. -/
noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ENNReal
namespace HarmonicMeasure.Heat

def vacancy (d : ℕ) (μ : Measure (Ambient d)) (t : ℝ) (x : Ambient d) : ℝ :=
  1-(regularizedPotential d μ t x).toReal

theorem regularizedPotential_lt_potential (d : ℕ) (hd : 3≤d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ=0)
    (hmass : 0<μ univ) (x : Ambient d) (hU : newtonianPotential d μ x≠∞)
    {t : ℝ} (ht : 0<t) : regularizedPotential d μ t x<newtonianPotential d μ x := by
  let σ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (density d μ s x)
  let G : ℝ → ℝ≥0∞ := (Ioi t).indicator F
  have hF : Measurable F :=
    ((density_joint_measurable d μ).comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
  have hsub : Ioi t⊆Ioi (0 : ℝ) := fun s hs => ht.trans hs
  have htail : (∫⁻ s,G s ∂σ)=regularizedPotential d μ t x := by
    dsimp [G,σ,regularizedPotential]
    rw [lintegral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr hsub]
  have htotal : (∫⁻ s,F s ∂σ)=newtonianPotential d μ x :=
    (newtonianPotential_eq_lintegral_heat d hd μ x).symm
  have hfinite : (∫⁻ s,G s ∂σ)≠∞ := by
    rw [htail]
    exact regularizedPotential_ne_top d hd μ ht.le x hU
  have hinterval : σ (Ioo (0 : ℝ) t)≠0 := by
    dsimp [σ]
    rw [Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.mpr (show Ioo (0 : ℝ) t⊆Ioi (0 : ℝ) from fun s hs => hs.1)]
    simpa only [Real.volume_Ioo,sub_zero,ne_eq,ENNReal.ofReal_eq_zero] using not_le_of_gt ht
  have hstrict : (∫⁻ s,G s ∂σ)<∫⁻ s,F s ∂σ :=
    lintegral_strict_mono_of_ae_le_of_ae_lt_on hF.aemeasurable hfinite
      (ae_of_all _ (fun s => Set.indicator_le_self _ _ s)) hinterval
      (ae_of_all _ fun s hs => by
        have hs0 : 0<s := hs.1
        have hst : ¬t<s := not_lt_of_ge hs.2.le
        have hp : 0<F s := ENNReal.ofReal_pos.mpr (density_pos d μ K hK hμ hmass hs0 x)
        simpa [G,hst] using hp)
  rwa [htail,htotal] at hstrict

theorem regularizedPotential_lt_one (d : ℕ) (hd : 3≤d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ=0)
    (hmass : 0<μ univ) (hU : ∀ x,newtonianPotential d μ x≤1)
    {t : ℝ} (ht : 0<t) (x : Ambient d) : regularizedPotential d μ t x<1 :=
  (regularizedPotential_lt_potential d hd μ K hK hμ hmass x
    (ne_top_of_le_ne_top (by simp) (hU x)) ht).trans_le (hU x)

theorem vacancy_pos_le_one (d : ℕ) (hd : 3≤d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ=0)
    (hmass : 0<μ univ) (hU : ∀ x,newtonianPotential d μ x≤1)
    {t : ℝ} (ht : 0<t) (x : Ambient d) : 0<vacancy d μ t x ∧ vacancy d μ t x≤1 := by
  have hlt := regularizedPotential_lt_one d hd μ K hK hμ hmass hU ht x
  have hfinite : regularizedPotential d μ t x≠∞ := ne_top_of_lt hlt
  have hreal : (regularizedPotential d μ t x).toReal<1 := by
    have hh := (ENNReal.toReal_lt_toReal hfinite (by simp : (1 : ℝ≥0∞)≠∞)).mpr hlt
    simpa only [ENNReal.toReal_one] using hh
  constructor
  · exact sub_pos.mpr hreal
  · exact sub_le_self _ ENNReal.toReal_nonneg

end HarmonicMeasure.Heat
