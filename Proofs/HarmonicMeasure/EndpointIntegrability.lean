module

public import HarmonicMeasure.EndpointAveraging

@[expose] public section


/-! The two genuine Fubini integrability consequences behind signed endpoint
averaging. The product-measure argument is reused from EndpointAveraging;
Mathlib supplies integrable product indicators and Bochner Fubini. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace HarmonicMeasure.Contact

theorem endpoint_law_integrability (ν : Measure ℝ) (hν : IsProbabilityMeasure ν)
    (U : ℝ → ℝ) (X : ℝ) (hX : 0<X)
    (hsupport : ν (Ioc (0 : ℝ) X)ᶜ=0)
    (hU : ∀ z ∈ Ioo (0 : ℝ) X, 0≤U z)
    (htail : ∀ z ∈ Ioo (0 : ℝ) X, ν (Ioi z)=ENNReal.ofReal (U z))
    (k : ℝ → ℝ) (hk : IntegrableOn k (Ioo (0 : ℝ) X)) :
    Integrable (fun t => ∫ z in (0 : ℝ)..t, k z) ν ∧
      IntegrableOn (fun z => U z*k z) (Ioo (0 : ℝ) X) := by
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
  constructor
  · exact hj.integral_prod_left.congr (ht_mem.mono fun t ht => hinner t ht)
  · exact hj.integral_prod_right.congr (hz_mem.mono fun z hz => houter z hz)


end HarmonicMeasure.Contact
