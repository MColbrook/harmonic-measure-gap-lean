module

public import HarmonicMeasure.Relaxation.Cutoff
public import HarmonicMeasure.Relaxation.Minorants

@[expose] public section


/-! Uniform endpoint stability away from the zero cutoff. The constant is
explicit and independent of curvature h; the sign of the interior coefficient
is treated before estimating its possible loss. -/

noncomputable section
open Set MeasureTheory intervalIntegral

namespace HarmonicMeasure.Contact

theorem cutoff_endpoint_stability {m : ℕ} (hm : 2≤m)
    {G : ℝ → ℝ} (hG : Relaxation.IsWeight G) (M : ℝ) (hM : 0≤M)
    (hGM : ∀ z ∈ Icc (0 : ℝ) 2, G z≤M)
    {ε h t : ℝ} (hε : 0<ε) (ht : Relaxation.EndpointAdmissible m h t)
    (hεt : 2*ε≤t) :
    Relaxation.endpoint m G h t-4*(3 : ℝ)^(m-1)*M*ε≤
      Relaxation.endpoint m (Relaxation.cutoffWeight G ε) h t := by
  have hmR : (2 : ℝ)≤m := by exact_mod_cast hm
  have hm0 : 0<(m : ℝ) := by linarith
  obtain ⟨KG,hKG⟩ := hG.lipschitz
  have hGc : ContinuousOn G (Icc (0 : ℝ) 2) := hKG.continuousOn
  let L := Relaxation.cutoffWeight G ε
  let K : ℝ → ℝ := fun z => (1+h*z/(m : ℝ))^(m-1)
  let I : ℝ := ∫ z in (0 : ℝ)..t, K z*G z
  let Iε : ℝ := ∫ z in (0 : ℝ)..t, K z*L z
  let a : ℝ := h*(1-(1-1/(m : ℝ))*h)
  have hLc : ContinuousOn L (Icc (0 : ℝ) 2) :=
    hGc.mul (Relaxation.cutoff_continuous ε).continuousOn
  have hI : IntervalIntegrable (fun z => K z*G z) volume 0 t :=
    Relaxation.endpoint_integrand_integrable hGc ht.1.le ht.2.1
  have hIε : IntervalIntegrable (fun z => K z*L z) volume 0 t :=
    Relaxation.endpoint_integrand_integrable hLc ht.1.le ht.2.1
  have hLt : L t=G t := by
    simp only [L,Relaxation.cutoffWeight,Relaxation.cutoff_eq_one hε hεt,mul_one]
  have hD0 : 0≤I-Iε := by
    have hb := Relaxation.cutoff_integral_le hm hGc hG.nonnegative hε ht
    rw [Relaxation.cutoff_eq_one hε hεt,one_mul] at hb
    exact sub_nonneg.mpr hb
  have hR : Relaxation.endpoint m G h t-Relaxation.endpoint m L h t=a*(I-Iε) := by
    unfold Relaxation.endpoint
    rw [hLt]
    dsimp [a,I,Iε,K]
    ring
  have hLoss : a*(I-Iε)≤4*(3 : ℝ)^(m-1)*M*ε := by
    by_cases ha : a≤0
    · exact (mul_nonpos_of_nonpos_of_nonneg ha hD0).trans (by positivity)
    have ha0 : 0<a := lt_of_not_ge ha
    have hprod : 0<h*((m : ℝ)-((m : ℝ)-1)*h) := by
      have hh := mul_pos ha0 hm0
      convert hh using 1
      dsimp [a]
      field_simp
      <;> ring
    have hh0 : 0<h := by
      by_contra hn
      have hh : h≤0 := le_of_not_gt hn
      have hf : 0≤(m : ℝ)-((m : ℝ)-1)*h := by
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0≤(m : ℝ)-1) hh]
      have := mul_nonpos_of_nonpos_of_nonneg hh hf
      linarith
    have hf0 : 0<(m : ℝ)-((m : ℝ)-1)*h := by
      rcases mul_pos_iff.mp hprod with hp | hn
      · exact hp.2
      · linarith [hn.1]
    have hh2 : h≤2 := by
      by_contra hn
      have hh : 2<h := lt_of_not_ge hn
      nlinarith [mul_nonneg (by linarith : 0≤(m : ℝ)-1) (by linarith : 0≤h-2)]
    have hfrac : 0≤1-1/(m : ℝ) := by
      have hdiv : 1/(m : ℝ)≤1 := (div_le_iff₀ hm0).mpr (by linarith)
      linarith
    have ha2 : a≤2 := by
      have hn := mul_nonneg (mul_nonneg hfrac hh0.le) hh0.le
      dsimp [a]
      nlinarith
    let f : ℝ → ℝ := fun z => K z*(G z-L z)
    have hKc : Continuous K := by dsimp [K]; fun_prop
    have hfc : ContinuousOn f (Icc (0 : ℝ) 2) := hKc.continuousOn.mul (hGc.sub hLc)
    have hε0 : 0≤2*ε := by positivity
    have hε2 : 2*ε≤2 := hεt.trans ht.2.1
    have hIf0 : IntervalIntegrable f volume 0 (2*ε) :=
      (hfc.mono (Icc_subset_Icc le_rfl hε2)).intervalIntegrable_of_Icc hε0
    have hIft : IntervalIntegrable f volume (2*ε) t :=
      (hfc.mono (Icc_subset_Icc hε0 ht.2.1)).intervalIntegrable_of_Icc hεt
    have hTail : (∫ z in (2*ε)..t, f z)=0 := by
      calc
        _ = ∫ _z in (2*ε)..t, (0 : ℝ) := by
          apply integral_congr
          intro z hz
          rw [uIcc_of_le hεt] at hz
          change K z*(G z-Relaxation.cutoffWeight G ε z)=0
          simp only [Relaxation.cutoffWeight,Relaxation.cutoff_eq_one hε hz.1,
            mul_one,sub_self,mul_zero]
        _ = 0 := intervalIntegral.integral_zero
    have hDI : I-Iε=∫ z in (0 : ℝ)..t, f z := by
      dsimp [I,Iε]
      rw [← intervalIntegral.integral_sub hI hIε]
      apply integral_congr
      intro z _
      dsimp [f]
      ring
    have hBound : (∫ z in (0 : ℝ)..(2*ε), f z)≤(2*ε)*((3 : ℝ)^(m-1)*M) := by
      calc
        _ ≤ ∫ _z in (0 : ℝ)..(2*ε), ((3 : ℝ)^(m-1)*M) := by
          apply integral_mono_on hε0 hIf0 intervalIntegrable_const
          intro z hz
          have hz2 : z ∈ Icc (0 : ℝ) 2 := ⟨hz.1,hz.2.trans hε2⟩
          have hhz : h*z≤4 := by
            calc
              h*z≤2*z := mul_le_mul_of_nonneg_right hh2 hz.1
              _ ≤ 4 := by linarith [hz2.2]
          have hb0 : 0≤1+h*z/(m : ℝ) := by
            have hd := div_nonneg (mul_nonneg hh0.le hz.1) hm0.le
            linarith
          have hb3 : 1+h*z/(m : ℝ)≤3 := by
            have hd : h*z/(m : ℝ)≤2 := (div_le_iff₀ hm0).mpr (by nlinarith)
            linarith
          have hKb : K z≤(3 : ℝ)^(m-1) := by dsimp [K]; gcongr
          have hL0 : 0≤L z := mul_nonneg (hG.nonnegative z hz2) (Relaxation.cutoff_nonnegative ε z)
          have hLle : L z≤G z :=
            mul_le_of_le_one_right (hG.nonnegative z hz2) (Relaxation.cutoff_le_one ε z)
          have hDiff0 : 0≤G z-L z := sub_nonneg.mpr hLle
          have hDiffM : G z-L z≤M := by linarith [hGM z hz2]
          exact mul_le_mul hKb hDiffM hDiff0 (by positivity)
        _ = _ := by simp [intervalIntegral.integral_const,smul_eq_mul]; ring
    have hDBound : I-Iε≤(2*ε)*((3 : ℝ)^(m-1)*M) := by
      rw [hDI,← intervalIntegral.integral_add_adjacent_intervals hIf0 hIft,hTail,add_zero]
      exact hBound
    have hprodBound := mul_le_mul ha2 hDBound hD0 (by norm_num : (0 : ℝ)≤2)
    nlinarith [hprodBound]
  linarith [hR]


end HarmonicMeasure.Contact
