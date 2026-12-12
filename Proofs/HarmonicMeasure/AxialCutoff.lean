module

public import HarmonicMeasure.AxialIdentity
public import HarmonicMeasure.Relaxation.Cutoff

@[expose] public section


/-!
The axial identity at the genuine lower limit zero for the paper's Lipschitz
weights multiplied by its literal cutoff. Nondifferentiability at finitely
many or null radii is handled by the absolutely-continuous FTC, not by an
extra differentiability assumption.
-/

noncomputable section
open Set Filter MeasureTheory intervalIntegral
open scoped Topology

namespace HarmonicMeasure.Contact

theorem endpoint_eq_axialPrimitive (m : ℕ) (h t : ℝ) (L : ℝ → ℝ) :
    Relaxation.endpoint m L h t = axialPrimitive m h t * L t +
      ∫ z in (0 : ℝ)..t, axialKernel m h z * L z := by
  have heq : (∫ z in (0 : ℝ)..t, axialKernel m h z * L z) =
      h*(1-(1-1/(m : ℝ))*h)*
        (∫ z in (0 : ℝ)..t, (1+h*z/(m : ℝ))^(m-1)*L z) := by
    simp only [axialKernel, mul_assoc, intervalIntegral.integral_const_mul]
  rw [heq]
  rfl

theorem deriv_zero_inside_zero_interval {L : ℝ → ℝ} {a z : ℝ}
    (hL0 : ∀ w ∈ Icc (0 : ℝ) a, L w=0) (hz : z ∈ Ioo (0 : ℝ) a) :
    deriv L z=0 := by
  have heq : L =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
    filter_upwards [Ioo_mem_nhds hz.1 hz.2] with w hw
    exact hL0 w ⟨hw.1.le, hw.2.le⟩
  exact ((hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq heq).deriv

/-- Full zero-endpoint identity for any absolutely continuous weight that
vanishes in a genuine neighbourhood of zero. -/
theorem axial_integral_identity_cutoff {m : ℕ} (hm : 1≤m)
    (h : ℝ) (L : ℝ → ℝ) {t : ℝ} (ht : 0<t)
    (hL : AbsolutelyContinuousOnInterval L 0 t)
    (hzero : ∃ a : ℝ, 0<a ∧ ∀ z ∈ Icc (0 : ℝ) a, L z=0) :
    IntervalIntegrable (fun z => radialIntegrand ((1+h*z/(m : ℝ))^m)
      (h*(1+h*z/(m : ℝ))^m) (L z) (deriv L z) z) volume 0 t ∧
      (∫ z in (0 : ℝ)..t, radialIntegrand ((1+h*z/(m : ℝ))^m)
        (h*(1+h*z/(m : ℝ))^m) (L z) (deriv L z) z) =
          Relaxation.endpoint m L h t := by
  obtain ⟨a, ha, hLa⟩ := hzero
  let b : ℝ := min a (t/2)
  have hb : 0<b := lt_min ha (half_pos ht)
  have hbt : b<t := (min_le_right a (t/2)).trans_lt (half_lt_self ht)
  have hLb : ∀ z ∈ Icc (0 : ℝ) b, L z=0 := by
    intro z hz
    exact hLa z ⟨hz.1, hz.2.trans (min_le_left a (t/2))⟩
  have hLbt : AbsolutelyContinuousOnInterval L b t := by
    apply hL.mono
    rw [uIcc_of_le hbt.le, uIcc_of_le ht.le]
    exact Icc_subset_Icc hb.le le_rfl
  let j : ℝ → ℝ := fun z => radialIntegrand ((1+h*z/(m : ℝ))^m)
    (h*(1+h*z/(m : ℝ))^m) (L z) (deriv L z) z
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
  have hj0 : (∫ z in (0 : ℝ)..b, j z)=0 := by
    rw [intervalIntegral.integral_of_le hb.le,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, integral_congr_ae hjAE, MeasureTheory.integral_zero]
  obtain ⟨hjIbt, hjbt⟩ := axial_integral_identity_away_zero hm h L hb hbt.le hLbt
  have hjIt : IntervalIntegrable j volume 0 t := hjI0.trans hjIbt
  have hjSplit : (∫ z in (0 : ℝ)..t, j z) = ∫ z in b..t, j z := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hjI0 hjIbt, hj0, zero_add]
  have hk : Continuous (axialKernel m h) := by unfold axialKernel; fun_prop
  have hkIt : IntervalIntegrable (fun z => axialKernel m h z*L z) volume 0 t :=
    (hk.continuousOn.mul hL.continuousOn).intervalIntegrable
  have hL0b : AbsolutelyContinuousOnInterval L 0 b := hL.mono (by
    rw [uIcc_of_le hb.le, uIcc_of_le ht.le]; exact Icc_subset_Icc le_rfl hbt.le)
  have hkI0 : IntervalIntegrable (fun z => axialKernel m h z*L z) volume 0 b :=
    (hk.continuousOn.mul hL0b.continuousOn).intervalIntegrable
  have hkIbt : IntervalIntegrable (fun z => axialKernel m h z*L z) volume b t :=
    (hk.continuousOn.mul hLbt.continuousOn).intervalIntegrable
  have hk0 : (∫ z in (0 : ℝ)..b, axialKernel m h z*L z)=0 := by
    calc
      _ = ∫ _z in (0 : ℝ)..b, (0 : ℝ) := by
        apply integral_congr
        intro z hz
        rw [uIcc_of_le hb.le] at hz
        change axialKernel m h z * L z = 0
        rw [hLb z hz, mul_zero]
      _ = 0 := intervalIntegral.integral_zero
  have hkSplit : (∫ z in (0 : ℝ)..t, axialKernel m h z*L z) =
      ∫ z in b..t, axialKernel m h z*L z := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hkI0 hkIbt, hk0, zero_add]
  refine ⟨hjIt, ?_⟩
  change (∫ z in (0 : ℝ)..t, j z)=_
  rw [hjSplit, hjbt, endpoint_eq_axialPrimitive, hLb b ⟨hb.le, le_rfl⟩,
    mul_zero, sub_zero, hkSplit]

theorem cutoff_lipschitz (ε : ℝ) : ∃ K : NNReal, LipschitzWith K (Relaxation.cutoff ε) := by
  have haff : LipschitzWith ‖ε⁻¹‖₊ (fun x : ℝ => (x-ε)/ε) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have heq : (x-ε)/ε-(y-ε)/ε = (x-y)*ε⁻¹ := by ring
    rw [Real.dist_eq, Real.dist_eq, heq, abs_mul]
    change |x-y| * |ε⁻¹| ≤ ‖ε⁻¹‖ * |x-y|
    rw [Real.norm_eq_abs, mul_comm]
  have hc0 : LipschitzWith 0 (fun _ : ℝ => (0 : ℝ)) :=
    LipschitzWith.of_dist_le_mul (by intro x y; simp)
  have hc1 : LipschitzWith 0 (fun _ : ℝ => (1 : ℝ)) :=
    LipschitzWith.of_dist_le_mul (by intro x y; simp)
  have hc := hc0.max (hc1.min haff)
  exact ⟨_, hc⟩

theorem cutoffWeight_absolutelyContinuous {G : ℝ → ℝ}
    (hG : Relaxation.IsWeight G) (ε : ℝ) {t : ℝ} (ht : 0≤t) (ht2 : t≤2) :
    AbsolutelyContinuousOnInterval (Relaxation.cutoffWeight G ε) 0 t := by
  obtain ⟨KG, hKG⟩ := hG.lipschitz
  have hGac : AbsolutelyContinuousOnInterval G 0 t := by
    apply (hKG.mono ?_).absolutelyContinuousOnInterval
    rw [uIcc_of_le ht]
    exact Icc_subset_Icc le_rfl ht2
  obtain ⟨Kχ, hχ⟩ := cutoff_lipschitz ε
  exact hGac.fun_mul hχ.lipschitzOnWith.absolutelyContinuousOnInterval

/-- The literal cutoff weight from Proposition 5.1 satisfies the actual
signed axial identity, including every admissible endpoint. -/
theorem axial_integral_identity_literal_cutoff {m : ℕ} (hm : 1≤m)
    {G : ℝ → ℝ} (hG : Relaxation.IsWeight G) {ε : ℝ} (hε : 0<ε)
    (h : ℝ) {t : ℝ} (ht : Relaxation.EndpointAdmissible m h t) :
    IntervalIntegrable (fun z => radialIntegrand ((1+h*z/(m : ℝ))^m)
      (h*(1+h*z/(m : ℝ))^m) (Relaxation.cutoffWeight G ε z)
        (deriv (Relaxation.cutoffWeight G ε) z) z) volume 0 t ∧
      (∫ z in (0 : ℝ)..t, radialIntegrand ((1+h*z/(m : ℝ))^m)
        (h*(1+h*z/(m : ℝ))^m) (Relaxation.cutoffWeight G ε z)
          (deriv (Relaxation.cutoffWeight G ε) z) z) =
        Relaxation.endpoint m (Relaxation.cutoffWeight G ε) h t := by
  apply axial_integral_identity_cutoff hm h _ ht.1
    (cutoffWeight_absolutelyContinuous hG ε ht.1.le ht.2.1)
  refine ⟨ε, hε, ?_⟩
  intro z hz
  simp only [Relaxation.cutoffWeight, Relaxation.cutoff_eq_zero hε hz.2, mul_zero]


end HarmonicMeasure.Contact
