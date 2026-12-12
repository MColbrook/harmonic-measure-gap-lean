module

public import HarmonicMeasure.EndpointLaw
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section


noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators

namespace HarmonicMeasure.Contact

/-- Signed L1 endpoint averaging. Product integrability is proved before
Fubini is applied; changing sign of k does not invalidate this comparison. -/
theorem endpoint_law_averaging (ν : Measure ℝ) (hν : IsProbabilityMeasure ν)
    (U : ℝ → ℝ) (X : ℝ) (hX : 0<X)
    (hsupport : ν (Ioc (0 : ℝ) X)ᶜ=0)
    (hU : ∀ z ∈ Ioo (0 : ℝ) X, 0≤U z)
    (htail : ∀ z ∈ Ioo (0 : ℝ) X, ν (Ioi z)=ENNReal.ofReal (U z))
    (k : ℝ → ℝ) (hk : IntegrableOn k (Ioo (0 : ℝ) X)) :
    (∫ t, (∫ z in (0 : ℝ)..t, k z) ∂ν) =
      ∫ z in (0 : ℝ)..X, U z*k z := by
  letI : IsProbabilityMeasure ν := hν
  let σ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) X)
  let A : Set (ℝ × ℝ) := {p | p.2<p.1}
  let j : ℝ → ℝ → ℝ := fun t z => A.indicator (fun p => k p.2) (t,z)
  have hA : MeasurableSet A := (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hb : Integrable (fun p : ℝ × ℝ => k p.2) (ν.prod σ) := by
    simpa only [one_mul] using (integrable_const (1 : ℝ) (μ := ν)).mul_prod hk
  have hj : Integrable (Function.uncurry j) (ν.prod σ) := hb.indicator hA
  have ht_mem : ∀ᵐ t ∂ν, t ∈ Ioc (0 : ℝ) X := by
    rw [ae_iff]
    exact hsupport
  have hz_mem : ∀ᵐ z ∂σ, z ∈ Ioo (0 : ℝ) X := ae_restrict_mem measurableSet_Ioo
  have hinner (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) X) :
      (∫ z, j t z ∂σ) = ∫ z in (0 : ℝ)..t, k z := by
    change (∫ z, (Iio t).indicator k z ∂σ) = _
    rw [integral_indicator measurableSet_Iio]
    have hr : σ.restrict (Iio t) = volume.restrict (Ioo (0 : ℝ) t) := by
      dsimp [σ]
      rw [Measure.restrict_restrict measurableSet_Iio]
      congr 1
      ext z
      simp only [mem_inter_iff, mem_Iio, mem_Ioo]
      constructor
      · rintro ⟨hzt, hz0, _⟩
        exact ⟨hz0, hzt⟩
      · rintro ⟨hz0, hzt⟩
        exact ⟨hzt, hz0, lt_of_lt_of_le hzt ht.2⟩
    change (∫ z, k z ∂σ.restrict (Iio t)) = _
    rw [hr, intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
  have houter (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) X) :
      (∫ t, j t z ∂ν) = U z*k z := by
    change (∫ t, (Ioi z).indicator (fun _ => k z) t ∂ν) = _
    rw [integral_indicator measurableSet_Ioi, setIntegral_const]
    change (ν (Ioi z)).toReal*k z = U z*k z
    rw [htail z hz, ENNReal.toReal_ofReal (hU z hz)]
  calc
    (∫ t, (∫ z in (0 : ℝ)..t, k z) ∂ν) = ∫ t, (∫ z, j t z ∂σ) ∂ν :=
      (integral_congr_ae (ht_mem.mono (fun t ht => hinner t ht))).symm
    _ = ∫ z, (∫ t, j t z ∂ν) ∂σ := integral_integral_swap hj
    _ = ∫ z, U z*k z ∂σ := integral_congr_ae (hz_mem.mono (fun z hz => houter z hz))
    _ = ∫ z in (0 : ℝ)..X, U z*k z := by
      rw [intervalIntegral.integral_of_le hX.le, integral_Ioc_eq_integral_Ioo]

/-- The actual contact ratio has a genuine endpoint-law averaging formula,
valid simultaneously for every signed integrable radial integrand. -/
theorem exists_jacobian_endpoint_averaging {m : ℕ} (hm : 1≤m)
    (eigenvalues : Fin m → ℝ) (h X : ℝ) (hX : 0<X)
    (htrace : (∑ i, eigenvalues i) = -h)
    (hcontact : ∀ z ∈ Ico (0 : ℝ) X, ∀ i, 0<1-z*eigenvalues i) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν (Ioc (0 : ℝ) X)ᶜ=0 ∧
      ∀ k : ℝ → ℝ, IntegrableOn k (Ioo (0 : ℝ) X) →
        (∫ t, (∫ z in (0 : ℝ)..t, k z) ∂ν) =
          ∫ z in (0 : ℝ)..X, jacobianRatio eigenvalues h z*k z := by
  obtain ⟨ν, hν, hs, htail⟩ := exists_jacobian_endpoint_law hm eigenvalues h X hX htrace hcontact
  refine ⟨ν, hν, hs, ?_⟩
  intro k hk
  apply endpoint_law_averaging ν hν _ X hX hs ?_ ?_ k hk
  · intro z hz
    exact (jacobianRatio_bounds hm eigenvalues h X hX htrace hcontact z ⟨hz.1.le, hz.2⟩).1.le
  · intro z hz
    exact htail z ⟨hz.1.le, hz.2⟩


end HarmonicMeasure.Contact
