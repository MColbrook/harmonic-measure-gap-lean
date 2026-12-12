module

public import HeatTailSemigroup
public import NewtonianFarField
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

@[expose] public section


/-! Every actual positive-time Newtonian heat tail of a finite compact source
vanishes at spatial infinity, including atomic sources.  The proof reuses
the proved normalized Newtonian far-field estimate and Mathlib's proper-space
norm filter theorem. No boundedness of the original singular potential is
assumed. -/

noncomputable section
open Set Filter MeasureTheory
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ZeroAtInfty

namespace HarmonicMeasure.Heat

theorem regularizedPotential_tendsto_cocompact (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun x => (regularizedPotential d μ τ x).toReal)
      (cocompact (Ambient d)) (𝓝 0) := by
  obtain ⟨M, hM, hsource⟩ := exists_ae_norm_bound_of_compact_source d μ K hK hμ
  let C := (newtonianCoefficient d).toReal * (μ univ).toReal * (2 : ℝ) ^ (d - 2)
  have hnorm : Tendsto (fun x : Ambient d => ‖x‖) (cocompact (Ambient d)) atTop :=
    tendsto_norm_cocompact_atTop
  have hp : Tendsto (fun x : Ambient d => ‖x‖ ^ (d - 2))
      (cocompact (Ambient d)) atTop := (tendsto_pow_atTop (by omega)).comp hnorm
  have hdecay : Tendsto (fun x : Ambient d => C / ‖x‖ ^ (d - 2))
      (cocompact (Ambient d)) (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hp) :
        Tendsto (fun x : Ambient d => C * (‖x‖ ^ (d - 2))⁻¹)
          (cocompact (Ambient d)) (𝓝 (C * 0)))
  have hbound : ∀ᶠ x in cocompact (Ambient d),
      (regularizedPotential d μ τ x).toReal ≤ C / ‖x‖ ^ (d - 2) := by
    filter_upwards [hnorm.eventually (eventually_ge_atTop (2 * M))] with x hx
    have hfinite : newtonianPotential d μ x ≠ ⊤ :=
      ne_top_of_le_ne_top (newtonianFarField_bound_ne_top d hd μ hM hx)
        (newtonianPotential_le_farField d μ hM hsource hx)
    calc
      _ ≤ (newtonianPotential d μ x).toReal :=
        ENNReal.toReal_mono hfinite (regularizedPotential_le d hd μ hτ.le x)
      _ ≤ C / ‖x‖ ^ (d - 2) := by
        have h := newtonianPotential_toReal_le_farField d hd μ hM hsource hx
        simpa only [C, div_pow, div_div_eq_mul_div] using h
  exact squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) hbound hdecay

def regularizedPotentialC0 (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    (τ : ℝ) (hτ : 0 < τ) : C₀(Ambient d, ℝ) :=
  ⟨⟨fun x => (regularizedPotential d μ τ x).toReal,
    (regularizedPotential_contDiff d hd μ hτ K hK hμ).continuous⟩,
    regularizedPotential_tendsto_cocompact d hd μ K hK hμ hτ⟩

theorem regularizedPotentialC0_apply (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    (τ : ℝ) (hτ : 0 < τ) (x : Ambient d) :
    regularizedPotentialC0 d hd μ K hK hμ τ hτ x =
      (regularizedPotential d μ τ x).toReal := rfl


end HarmonicMeasure.Heat
