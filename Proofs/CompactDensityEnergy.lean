module

public import NewtonianCompactPotential
public import NewtonianEnergyCauchy

@[expose] public section


/-! Actual bounded compact volume densities have finite normalized Newtonian
energy. The compact-volume case is derived from the genuine locally L1
potential and its volume-a.e. ENNReal identification. The a.e. finiteness
check is retained before converting ENNReal values to real numbers. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal

namespace HarmonicMeasure.Potential

def compactDensityMeasure (d : ℕ) (f : Euclidean d → ℝ) : Measure (Euclidean d) :=
  volume.withDensity (fun x => ENNReal.ofReal (f x))

theorem isFinite_compactDensityMeasure (d : ℕ) {f : Euclidean d → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) (h0 : ∀ x, 0 ≤ f x) :
    IsFiniteMeasure (compactDensityMeasure d f) := by
  have hi : Integrable f (volume : Measure (Euclidean d)) := hf.integrable_of_hasCompactSupport hc
  refine ⟨?_⟩
  simpa only [compactDensityMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] using
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)).mp hi.hasFiniteIntegral

theorem compactDensityMeasure_carried (d : ℕ) (f : Euclidean d → ℝ) :
    compactDensityMeasure d f (tsupport f)ᶜ = 0 := by
  rw [compactDensityMeasure, withDensity_apply _ (isClosed_tsupport f).measurableSet.compl]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem (isClosed_tsupport f).measurableSet.compl] with x hx
  have hf0 : f x = 0 := by
    by_contra hn
    exact hx (subset_closure hn)
  simp only [hf0, ENNReal.ofReal_zero, Pi.zero_apply]

theorem newtonianEnergy_mono (d : ℕ) {μ ν : Measure (Euclidean d)} [SFinite ν]
    (h : μ ≤ ν) : newtonianEnergy d μ ≤ newtonianEnergy d ν := by
  unfold newtonianEnergy weightedRieszEnergy
  exact lintegral_mono' (Measure.prod_mono h h) le_rfl

theorem newtonianEnergy_smul (d : ℕ) (a : ℝ≥0∞)
    (μ : Measure (Euclidean d)) [SFinite μ] :
    newtonianEnergy d (a • μ) = a ^ 2 * newtonianEnergy d μ :=
  weightedRieszEnergy_smul (newtonianCoefficient d) a (d - 2) μ

theorem newtonianEnergy_restrict_volume_compact_ne_top (d : ℕ) (hd : 3 ≤ d)
    (K : Set (Euclidean d)) (hK : IsCompact K) :
    newtonianEnergy d (volume.restrict K) ≠ ⊤ := by
  let ν : Measure (Euclidean d) := volume.restrict K
  let _ : IsFiniteMeasure ν := ⟨by simpa only [ν, Measure.restrict_apply_univ] using hK.measure_lt_top⟩
  have hs : ν Kᶜ = 0 := by simp [ν, Measure.restrict_apply, hK.measurableSet]
  have hi : Integrable (fun x => (newtonianPotential d ν x).toReal) ν :=
    (locallyIntegrable_newtonianPotential_toReal_of_compact_source d hd ν K hK hs).integrableOn_isCompact hK
  have hf : ∀ᵐ x ∂ν, newtonianPotential d ν x ≠ ⊤ :=
    ae_restrict_of_ae (ae_newtonianPotential_ne_top_of_compact_source d hd ν K hK hs)
  rw [newtonianEnergy_eq_lintegral_potential]
  have he : (∫⁻ x, newtonianPotential d ν x ∂ν) =
      ∫⁻ x, ENNReal.ofReal (newtonianPotential d ν x).toReal ∂ν := by
    apply lintegral_congr_ae
    filter_upwards [hf] with x hx
    exact (ENNReal.ofReal_toReal hx).symm
  rw [he]
  exact ne_of_lt ((hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg)).mp hi.hasFiniteIntegral)

theorem newtonianEnergy_compactDensityMeasure_ne_top (d : ℕ) (hd : 3 ≤ d)
    {f : Euclidean d → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    newtonianEnergy d (compactDensityMeasure d f) ≠ ⊤ := by
  let K := tsupport f
  have hK : IsCompact K := hc
  let ν : Measure (Euclidean d) := volume.restrict K
  let _ : IsFiniteMeasure ν := ⟨by simpa only [ν, Measure.restrict_apply_univ] using hK.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hf
  let B : ℝ := |C| + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hb (x : Euclidean d) : f x ≤ B := by
    have h := hC x
    rw [Real.norm_eq_abs] at h
    dsimp [B]
    linarith [le_abs_self C, le_abs_self (f x)]
  have hle : compactDensityMeasure d f ≤ ENNReal.ofReal B • ν := by
    change volume.withDensity (fun x => ENNReal.ofReal (f x)) ≤ ENNReal.ofReal B • volume.restrict K
    rw [←withDensity_const, ←withDensity_indicator hK.measurableSet]
    apply withDensity_mono
    exact ae_of_all _ fun x => by
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        exact ENNReal.ofReal_le_ofReal (hb x)
      · rw [indicator_of_notMem hx]
        have hf0 : f x = 0 := by
          by_contra hn
          exact hx (subset_closure hn)
        simp only [hf0, ENNReal.ofReal_zero, le_refl]
  let _ : IsFiniteMeasure (ENNReal.ofReal B • ν) := by
    refine ⟨?_⟩
    simp only [Measure.smul_apply, smul_eq_mul]
    finiteness
  have hν : newtonianEnergy d ν ≠ ⊤ := newtonianEnergy_restrict_volume_compact_ne_top d hd K hK
  have hscaled : newtonianEnergy d (ENNReal.ofReal B • ν) ≠ ⊤ := by
    rw [newtonianEnergy_smul]
    finiteness
  exact ne_top_of_le_ne_top hscaled (newtonianEnergy_mono d hle)


end HarmonicMeasure.Potential
