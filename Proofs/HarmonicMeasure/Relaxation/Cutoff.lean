module

public import HarmonicMeasure.Relaxation.Defs

@[expose] public section


noncomputable section
open Set MeasureTheory intervalIntegral
set_option autoImplicit false

namespace HarmonicMeasure.Relaxation

theorem admissible_base_nonnegative {m : ℕ} (hm : 2 ≤ m)
    {h t z : ℝ} (ht : EndpointAdmissible m h t) (hz : z ∈ Icc (0 : ℝ) t) :
    0 ≤ 1+h*z/(m : ℝ) := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by linarith
  have hhz : -(m : ℝ) ≤ h*z := by
    by_cases hh : 0 ≤ h
    · nlinarith [mul_nonneg hh hz.1]
    · have hmul := mul_le_mul_of_nonpos_left hz.2 (le_of_not_ge hh)
      nlinarith [ht.2.2]
  have hdiv : 0 ≤ ((m : ℝ)+h*z)/(m : ℝ) := div_nonneg (by linarith) hm0.le
  convert hdiv using 1
  field_simp
  <;> ring

theorem cutoff_continuous (ε : ℝ) : Continuous (cutoff ε) := by
  unfold cutoff
  fun_prop

theorem endpoint_integrand_integrable {m : ℕ} {G : ℝ → ℝ}
    (hG : ContinuousOn G (Icc (0 : ℝ) 2)) {h t : ℝ}
    (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    IntervalIntegrable (fun z => (1+h*z/(m : ℝ))^(m-1)*G z) volume 0 t := by
  have hGc : ContinuousOn G (Icc (0 : ℝ) t) := hG.mono (Icc_subset_Icc le_rfl ht2)
  have hpoly : Continuous (fun z : ℝ => (1+h*z/(m : ℝ))^(m-1)) := by fun_prop
  exact (hpoly.continuousOn.mul hGc).intervalIntegrable_of_Icc ht0

theorem cutoff_integral_le {m : ℕ} (hm : 2 ≤ m) {G : ℝ → ℝ}
    (hG : ContinuousOn G (Icc (0 : ℝ) 2))
    (hG0 : ∀ z ∈ Icc (0 : ℝ) 2, 0 ≤ G z) {ε h t : ℝ}
    (hε : 0 < ε) (ht : EndpointAdmissible m h t) :
    (∫ z in (0 : ℝ)..t, (1+h*z/(m : ℝ))^(m-1)*cutoffWeight G ε z) ≤
      cutoff ε t*(∫ z in (0 : ℝ)..t, (1+h*z/(m : ℝ))^(m-1)*G z) := by
  have hcutcont : ContinuousOn (cutoffWeight G ε) (Icc (0 : ℝ) 2) :=
    hG.mul (cutoff_continuous ε).continuousOn
  have hI := endpoint_integrand_integrable hG ht.1.le ht.2.1 (h := h) (m := m)
  have hIc := endpoint_integrand_integrable hcutcont ht.1.le ht.2.1 (h := h) (m := m)
  rw [← intervalIntegral.integral_const_mul]
  apply integral_mono_on ht.1.le hIc (hI.const_mul (cutoff ε t))
  intro z hz
  have hz2 : z ∈ Icc (0 : ℝ) 2 := ⟨hz.1, hz.2.trans ht.2.1⟩
  have hK := pow_nonneg (admissible_base_nonnegative hm ht hz) (m-1)
  have hprod := mul_le_mul_of_nonneg_left (cutoff_monotone hε hz.2)
    (mul_nonneg hK (hG0 z hz2))
  simpa only [cutoffWeight, mul_assoc, mul_comm, mul_left_comm] using hprod

/-- A global linearly bounded minorant automatically gives the uniform cutoff
estimate. This proof includes the entire unbounded curvature domain. -/
theorem uniform_cutoff_lower {m : ℕ} (hm : 2 ≤ m) {G B : ℝ → ℝ}
    (hG : ContinuousOn G (Icc (0 : ℝ) 2))
    (hG0 : ∀ z ∈ Icc (0 : ℝ) 2, 0 ≤ G z)
    (C M : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hGM : ∀ z ∈ Icc (0 : ℝ) 2, G z ≤ M)
    (hB : ∀ h, |B h| ≤ C*(1+|h|))
    (hminor : ∀ h t, EndpointAdmissible m h t → B h ≤ endpoint m G h t)
    {ε h t : ℝ} (hε : 0 < ε) (ht : EndpointAdmissible m h t) :
    -(C+M*3^m)*(1+|h|) ≤ endpoint m (cutoffWeight G ε) h t := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by linarith
  have htI : t ∈ Icc (0 : ℝ) 2 := ⟨ht.1.le, ht.2.1⟩
  have hpow : 0 ≤ (3 : ℝ)^m := by positivity
  have hA : 0 ≤ C*(1+|h|) := by positivity
  have htot : 0 ≤ C+M*3^m := by positivity
  let a : ℝ := h*(1-(1-1/(m : ℝ))*h)
  by_cases ha : a ≤ 0
  · have hI := cutoff_integral_le hm hG hG0 hε ht
    have hmul := mul_le_mul_of_nonpos_left hI ha
    have hR : cutoff ε t*endpoint m G h t ≤ endpoint m (cutoffWeight G ε) h t := by
      dsimp [endpoint, cutoffWeight, a] at *
      nlinarith [hmul]
    have hBmin := (abs_le.mp (hB h)).1
    have hχ0 := cutoff_nonnegative ε t
    have hχ1 := cutoff_le_one ε t
    have hχB := mul_le_mul_of_nonneg_left hBmin hχ0
    have hχR := mul_le_mul_of_nonneg_left (hminor h t ht) hχ0
    have hχA := mul_le_mul_of_nonpos_right hχ1 (neg_nonpos.mpr hA)
    have hMpow : 0 ≤ M*3^m*(1+|h|) := by positivity
    nlinarith
  · have ha0 : 0 < a := lt_of_not_ge ha
    have hprod : 0 < h*((m : ℝ)-((m : ℝ)-1)*h) := by
      have hh := mul_pos ha0 hm0
      convert hh using 1
      dsimp [a]
      field_simp
      <;> ring
    have hh0 : 0 < h := by
      by_contra hn
      have hh : h ≤ 0 := le_of_not_gt hn
      have hf : 0 ≤ (m : ℝ)-((m : ℝ)-1)*h := by
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ (m : ℝ)-1) hh]
      have := mul_nonpos_of_nonpos_of_nonneg hh hf
      linarith
    have hf0 : 0 < (m : ℝ)-((m : ℝ)-1)*h := by
      rcases (mul_pos_iff.mp hprod) with hpos | hneg
      · exact hpos.2
      · linarith [hneg.1]
    have hh2 : h ≤ 2 := by
      by_contra hn
      have hh : 2 < h := lt_of_not_ge hn
      nlinarith [mul_nonneg (by linarith : 0 ≤ (m : ℝ)-1) (by linarith : 0 ≤ h-2)]
    have hht : h*t ≤ 4 := by
      calc
        h*t ≤ 2*t := mul_le_mul_of_nonneg_right hh2 ht.1.le
        _ ≤ 4 := by linarith [ht.2.1]
    have hb0 := admissible_base_nonnegative hm ht ⟨ht.1.le, le_rfl⟩
    have hb3 : 1+h*t/(m : ℝ) ≤ 3 := by
      have hd : h*t/(m : ℝ) ≤ 2 := (div_le_iff₀ hm0).mpr (by nlinarith)
      linarith
    have hCm0 : 0 ≤ (1+h*t/(m : ℝ))^m := pow_nonneg hb0 m
    have hCm3 : (1+h*t/(m : ℝ))^m ≤ (3 : ℝ)^m := by gcongr
    have hcG0 : 0 ≤ cutoffWeight G ε t :=
      mul_nonneg (hG0 t htI) (cutoff_nonnegative ε t)
    have hcGM : cutoffWeight G ε t ≤ M := by
      unfold cutoffWeight
      exact (mul_le_of_le_one_right (hG0 t htI) (cutoff_le_one ε t)).trans (hGM t htI)
    have hfactor : -1 ≤ 1/t+h-1 := by
      have := one_div_pos.mpr ht.1
      linarith
    have hprodM : (1+h*t/(m : ℝ))^m*cutoffWeight G ε t ≤ 3^m*M :=
      mul_le_mul hCm3 hcGM hcG0 hpow
    have hend : -(3^m*M) ≤ (1+h*t/(m : ℝ))^m*(1/t+h-1)*cutoffWeight G ε t := by
      have hnon := mul_nonneg (mul_nonneg hCm0 hcG0) (by linarith : 0 ≤ (1/t+h-1)+1)
      nlinarith
    have hIc0 : 0 ≤ ∫ z in (0 : ℝ)..t,
        (1+h*z/(m : ℝ))^(m-1)*cutoffWeight G ε z := by
      apply integral_nonneg ht.1.le
      intro z hz
      exact mul_nonneg (pow_nonneg (admissible_base_nonnegative hm ht hz) (m-1))
        (mul_nonneg (hG0 z ⟨hz.1, hz.2.trans ht.2.1⟩) (cutoff_nonnegative ε z))
    have hIa : 0 ≤ a*(∫ z in (0 : ℝ)..t,
        (1+h*z/(m : ℝ))^(m-1)*cutoffWeight G ε z) := mul_nonneg ha0.le hIc0
    have htail : 0 ≤ (C+M*3^m)*|h| := mul_nonneg htot (abs_nonneg h)
    dsimp [endpoint]
    change -(C+M*3^m)*(1+|h|) ≤
      (1+h*t/(m : ℝ))^m*(1/t+h-1)*cutoffWeight G ε t + a*_
    nlinarith


end HarmonicMeasure.Relaxation
