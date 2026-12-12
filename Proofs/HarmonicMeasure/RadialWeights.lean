module

public import HarmonicMeasure.AxialCutoff
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section


noncomputable section
open Set Filter MeasureTheory intervalIntegral
open scoped Topology

namespace HarmonicMeasure.Contact

theorem cutoff_gamma_monotone {G : ℝ → ℝ} (hG : Relaxation.IsWeight G)
    {ε : ℝ} (hε : 0<ε) :
    MonotoneOn (fun z => z*Relaxation.cutoffWeight G ε z) (Icc (0 : ℝ) 2) := by
  intro x hx y hy hxy
  have hg := hG.gamma_monotone hx hy hxy
  have hc := Relaxation.cutoff_monotone hε hxy
  have hh := mul_le_mul hg hc (Relaxation.cutoff_nonnegative ε x)
    (mul_nonneg hy.1 (hG.nonnegative y hy))
  simpa only [Relaxation.cutoffWeight, mul_assoc] using hh

/-- The sign used to discard the mixed Hessian contribution is a consequence
of the genuine weight class, almost everywhere at the actual cutoff. -/
theorem cutoff_gamma_derivative_nonnegative {G : ℝ → ℝ}
    (hG : Relaxation.IsWeight G) {ε : ℝ} (hε : 0<ε)
    {X : ℝ} (hX : 0<X) (hX2 : X≤2) :
    ∀ᵐ z ∂volume.restrict (Ioo (0 : ℝ) X),
      0≤Relaxation.cutoffWeight G ε z+z*deriv (Relaxation.cutoffWeight G ε) z := by
  let L := Relaxation.cutoffWeight G ε
  have hac := cutoffWeight_absolutelyContinuous hG ε hX.le hX2
  have hD := ae_restrict_of_ae (s := Ioo (0 : ℝ) X) hac.ae_differentiableAt
  filter_upwards [hD, ae_restrict_mem measurableSet_Ioo] with z hd hz
  have hdz : DifferentiableAt ℝ L z := hd (by
    rw [uIcc_of_le hX.le]; exact ⟨hz.1.le, hz.2.le⟩)
  have hn := (cutoff_gamma_monotone hG hε).derivWithin_nonneg (x := z)
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 (hz.2.trans_le hX2))] at hn
  have heq : deriv (fun w : ℝ => w*L w) z = L z+z*deriv L z := by
    convert! ((hasDerivAt_id z).fun_mul hdz.hasDerivAt).deriv using 1 <;> simp
  rw [heq] at hn
  exact hn

/-- Integrability of the literal radial expression follows from continuity
of its matrix coefficients and absolute continuity of its cutoff weight. -/
theorem radialIntegrand_integrable_cutoff (J M L : ℝ → ℝ)
    (hJ : Continuous J) (hM : Continuous M) {X : ℝ} (hX : 0<X)
    (hL : AbsolutelyContinuousOnInterval L 0 X)
    (hzero : ∃ a : ℝ, 0<a ∧ ∀ z ∈ Icc (0 : ℝ) a, L z=0) :
    IntervalIntegrable (fun z => radialIntegrand (J z) (M z) (L z) (deriv L z) z)
      volume 0 X := by
  obtain ⟨a, ha, hLa⟩ := hzero
  let b := min a (X/2)
  have hb : 0<b := lt_min ha (half_pos hX)
  have hbt : b<X := (min_le_right a (X/2)).trans_lt (half_lt_self hX)
  have hLb : ∀ z ∈ Icc (0 : ℝ) b, L z=0 := by
    intro z hz
    exact hLa z ⟨hz.1, hz.2.trans (min_le_left a (X/2))⟩
  let j : ℝ → ℝ := fun z => radialIntegrand (J z) (M z) (L z) (deriv L z) z
  have hjz : ∀ z ∈ Ioo (0 : ℝ) b, j z=0 := by
    intro z hz
    dsimp [j, radialIntegrand]
    rw [hLb z ⟨hz.1.le, hz.2.le⟩, deriv_zero_inside_zero_interval hLb hz]
    ring
  have hjAE : j =ᵐ[volume.restrict (Ioo (0 : ℝ) b)] (fun _ => (0 : ℝ)) := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall hjz
  have hjI0 : IntervalIntegrable j volume 0 b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le]
    exact (integrable_zero ℝ ℝ (volume.restrict (Ioo (0 : ℝ) b))).congr hjAE.symm
  have hac : AbsolutelyContinuousOnInterval L b X := hL.mono (by
    rw [uIcc_of_le hbt.le, uIcc_of_le hX.le]; exact Icc_subset_Icc hb.le le_rfl)
  have hz : ∀ z ∈ uIcc b X, z≠0 := by
    intro z hzm
    rw [uIcc_of_le hbt.le] at hzm
    exact ne_of_gt (hb.trans_le hzm.1)
  have hA : ContinuousOn (fun z => -J z/z^2+M z/z) (uIcc b X) :=
    (hJ.continuousOn.neg.div (continuousOn_id.pow 2) (fun z hzm => pow_ne_zero 2 (hz z hzm))).add
      (hM.continuousOn.div continuousOn_id hz)
  have hB : ContinuousOn (fun z => J z/z+M z-J z) (uIcc b X) :=
    ((hJ.continuousOn.div continuousOn_id hz).add hM.continuousOn).sub hJ.continuousOn
  have hAi : IntervalIntegrable (fun z => (-J z/z^2+M z/z)*L z) volume b X :=
    (hA.mul hac.continuousOn).intervalIntegrable
  have hBi : IntervalIntegrable (fun z => deriv L z*(J z/z+M z-J z)) volume b X :=
    hac.intervalIntegrable_deriv.mul_continuousOn hB
  have hbtI : IntervalIntegrable j volume b X := by
    apply (intervalIntegrable_congr (fun z _ => ?_)).mp (hAi.add hBi)
    dsimp [j, radialIntegrand]
    ring
  exact hjI0.trans hbtI

theorem radialIntegrand_integrable_literal_cutoff (J M : ℝ → ℝ)
    (hJ : Continuous J) (hM : Continuous M) {G : ℝ → ℝ}
    (hG : Relaxation.IsWeight G) {ε : ℝ} (hε : 0<ε)
    {X : ℝ} (hX : 0<X) (hX2 : X≤2) :
    IntervalIntegrable (fun z => radialIntegrand (J z) (M z)
      (Relaxation.cutoffWeight G ε z) (deriv (Relaxation.cutoffWeight G ε) z) z) volume 0 X := by
  apply radialIntegrand_integrable_cutoff J M _ hJ hM hX
    (cutoffWeight_absolutelyContinuous hG ε hX.le hX2)
  refine ⟨ε, hε, ?_⟩
  intro z hz
  simp only [Relaxation.cutoffWeight, Relaxation.cutoff_eq_zero hε hz.2, mul_zero]

theorem radialIntegrand_factor (J C h L D z : ℝ) (hC : C≠0) :
    radialIntegrand J (h*J) L D z =
      (J/C)*radialIntegrand C (h*C) L D z := by
  unfold radialIntegrand
  field_simp [hC]
  <;> ring


end HarmonicMeasure.Contact
