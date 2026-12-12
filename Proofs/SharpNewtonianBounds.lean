module

public import BrownianHittingProbability

@[expose] public section


/-! Sharp source-radius bounds for the actual normalized kernel, potential
and Brownian hitting energy. Both radii norm(x) + M and norm(x) - M are retained: their
ratio tends to one at infinity, unlike a fixed-factor far-field estimate.
-/

noncomputable section
open Set Filter MeasureTheory
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ENNReal

namespace HarmonicMeasure.Potential

theorem exists_positive_radius_of_compact (d : ℕ) (K : Set (Euclidean d)) (hK : IsCompact K) :
    ∃ M : ℝ, 0 < M ∧ ∀ y ∈ K, ‖y‖ ≤ M := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (f := fun x : Euclidean d => ‖x‖) continuous_norm.continuousOn
  refine ⟨|B| + 1, by positivity, ?_⟩
  intro y hy
  have hb : ‖y‖ ≤ B := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hB y hy
  linarith [le_abs_self B]

theorem newtonianPotential_ge_radius_sum (d : ℕ) (μ : Measure (Euclidean d))
    (M : ℝ) (hsource : ∀ᵐ y ∂μ, ‖y‖ ≤ M) (x : Euclidean d) :
    newtonianCoefficient d * μ univ / (ENNReal.ofReal (‖x‖ + M)) ^ (d - 2) ≤
      newtonianPotential d μ x := by
  have hpoint : ∀ᵐ y ∂μ, newtonianCoefficient d /
      (ENNReal.ofReal (‖x‖ + M)) ^ (d - 2) ≤ newtonianKernel d x y := by
    filter_upwards [hsource] with y hy
    have hdist : ‖x - y‖ ≤ ‖x‖ + M := (norm_sub_le x y).trans (add_le_add le_rfl hy)
    rw [newtonianKernel_eq, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' le_rfl (ENNReal.inv_le_inv.mpr
      (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hdist) (d - 2)))
  calc
    _ = ∫⁻ _y, newtonianCoefficient d / (ENNReal.ofReal (‖x‖ + M)) ^ (d - 2) ∂μ := by
      rw [lintegral_const]
      simp only [div_eq_mul_inv]
      ac_rfl
    _ ≤ _ := lintegral_mono_ae hpoint

theorem newtonianKernel_le_radius_gap (d : ℕ) (M : ℝ) (x y : Euclidean d)
    (hy : ‖y‖ ≤ M) :
    newtonianKernel d y x ≤ newtonianCoefficient d /
      (ENNReal.ofReal (‖x‖ - M)) ^ (d - 2) := by
  have htriangle : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x - y) y
  have hdist : ‖x‖ - M ≤ ‖x - y‖ := by linarith
  rw [newtonianKernel_eq, norm_sub_rev, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul' le_rfl (ENNReal.inv_le_inv.mpr
    (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hdist) (d - 2)))

end HarmonicMeasure.Potential
namespace HarmonicMeasure.Heat

theorem brownianExitLaw_energy_le_radius_gap (d : ℕ) (hd : 3 ≤ d)
    (K : Set (Ambient d)) (hK : IsClosed K) {x : Ambient d} (hx : x ∉ K)
    (M : ℝ) (hKbound : ∀ y ∈ K, ‖y‖ ≤ M) :
    newtonianEnergy d (brownianExitLaw d Kᶜ hK.isOpen_compl x) ≤
      (newtonianCoefficient d / (ENNReal.ofReal (‖x‖ - M)) ^ (d - 2)) *
        brownianExitLaw d Kᶜ hK.isOpen_compl x univ := by
  let ν := brownianExitLaw d Kᶜ hK.isOpen_compl x
  rw [newtonianEnergy_eq_lintegral_potential]
  calc
    _ ≤ ∫⁻ _y, newtonianCoefficient d / (ENNReal.ofReal (‖x‖ - M)) ^ (d - 2) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [show ∀ᵐ y ∂ν, y ∈ K from ae_iff.mpr
        (brownianExitLaw_carried_closed d K hK hx)] with y hy
      exact (newtonianPotential_brownianExitLaw_le_kernel d hd Kᶜ hK.isOpen_compl x y).trans
        (newtonianKernel_le_radius_gap d M x y (hKbound y hy))
    _ = _ := lintegral_const _

theorem brownianExitLaw_mass_ge_radius_sum (d : ℕ) (hd : 3 ≤ d)
    (K : Set (Ambient d)) (hK : IsCompact K) {x : Ambient d} (hx : x ∉ K)
    (M : ℝ) (hKbound : ∀ y ∈ K, ‖y‖ ≤ M) :
    newtonianCoefficient d * newtonianCapacityOn d K /
      (ENNReal.ofReal (‖x‖ + M)) ^ (d - 2) ≤
      brownianExitLaw d Kᶜ hK.isClosed.isOpen_compl x univ := by
  obtain ⟨g, hfinite, _hregular, hs, _hmassEnergy, hmass, _hdata⟩ :=
    canonicalCapacitaryMeasure_source_data d hd K hK
  let _ : IsFiniteMeasure (canonicalCapacitaryMeasure d hd K hK) := hfinite
  rw [brownianExitLaw_mass_eq_canonical_potential d hd K hK hx]
  rw [←hmass]
  apply newtonianPotential_ge_radius_sum
  filter_upwards [show ∀ᵐ y ∂canonicalCapacitaryMeasure d hd K hK, y ∈ K from ae_iff.mpr hs]
    with y hy
  exact hKbound y hy

theorem brownianExitLaw_mass_pos_of_capacity_ne_zero (d : ℕ) (hd : 3 ≤ d)
    (K : Set (Ambient d)) (hK : IsCompact K) (hcap : newtonianCapacityOn d K ≠ 0)
    {x : Ambient d} (hx : x ∉ K) :
    0 < brownianExitLaw d Kᶜ hK.isClosed.isOpen_compl x univ := by
  obtain ⟨M, _hM, hbound⟩ := exists_positive_radius_of_compact d K hK
  apply lt_of_lt_of_le _ (brownianExitLaw_mass_ge_radius_sum d hd K hK hx M hbound)
  apply ENNReal.div_pos
  · exact mul_ne_zero (newtonianCoefficient_pos d).ne' hcap
  · exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top


end HarmonicMeasure.Heat
