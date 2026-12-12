module

public import NewtonianCompactPotential

@[expose] public section


/-!
# Actual lower semicontinuity and the pointwise upper bound

Fatou's lemma applied to the literal normalized ENNReal kernel proves lower
semicontinuity of the actual potential. Full support of Euclidean volume
upgrades a proved almost-everywhere upper bound to an everywhere bound.
Finiteness almost everywhere is proved separately before using `toReal`.
Thus atomic infinities cannot be hidden by that real-valued representative.
-/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff ENNReal

namespace HarmonicMeasure.Potential
open BMCompactPDE

theorem newtonianKernel_continuous (d : ℕ) (hd : 3 ≤ d) :
    Continuous (fun z : Euclidean d × Euclidean d => newtonianKernel d z.1 z.2) :=
  (ENNReal.continuous_const_mul (newtonianCoefficient_ne_top d hd)).comp
    (rieszKernel_continuous (α := Euclidean d) (d - 2))

theorem lowerSemicontinuous_param_lintegral
    {X Y : Type*} [TopologicalSpace X] [FirstCountableTopology X] [MeasurableSpace Y]
    (μ : Measure Y) (k : X → Y → ℝ≥0∞)
    (hx : ∀ y, Continuous (fun x => k x y)) (hy : ∀ x, Measurable (k x)) :
    LowerSemicontinuous (fun x => ∫⁻ y, k x y ∂μ) := by
  apply lowerSemicontinuous_iff_le_liminf.mpr
  intro x
  have he (y : Y) : liminf (fun a : X => k a y) (𝓝 x) = k x y :=
    ((hx y).tendsto x).liminf_eq
  calc
    (∫⁻ y, k x y ∂μ) = ∫⁻ y, liminf (fun a : X => k a y) (𝓝 x) ∂μ :=
      lintegral_congr_ae (Eventually.of_forall (fun y => (he y).symm))
    _ ≤ _ := lintegral_liminf_le (μ := μ) (u := 𝓝 x) (f := k) hy

/-- Genuine lower semicontinuity of the actual extended-valued potential,
including its infinite diagonal. No finite-energy assumption is needed. -/
theorem lowerSemicontinuous_newtonianPotential (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Euclidean d)) : LowerSemicontinuous (newtonianPotential d μ) := by
  have hx (y : Euclidean d) : Continuous (fun x : Euclidean d => newtonianKernel d x y) := by
    have h := (newtonianKernel_continuous d hd).comp
      (continuous_id.prodMk (continuous_const : Continuous (fun _ : Euclidean d => y)))
    simpa only [Function.comp_def, id_eq] using h
  have hy (x : Euclidean d) : Measurable (fun y : Euclidean d => newtonianKernel d x y) := by
    have h := (newtonianKernel_continuous d hd).comp
      ((continuous_const : Continuous (fun _ : Euclidean d => x)).prodMk continuous_id)
    simpa only [Function.comp_def, id_eq] using h.measurable
  exact lowerSemicontinuous_param_lintegral μ (newtonianKernel d) hx hy

theorem lowerSemicontinuous_le_of_ae_volume_le {d : ℕ}
    {f : Euclidean d → ℝ≥0∞} (hf : LowerSemicontinuous f) {a : ℝ≥0∞}
    (hbound : ∀ᵐ x ∂volume, f x ≤ a) : ∀ x, f x ≤ a := by
  intro x
  by_contra hnot
  have hgt : a < f x := lt_of_not_ge hnot
  have hopen : IsOpen (f ⁻¹' Ioi a) := hf.isOpen_preimage a
  have hpos : 0 < volume (f ⁻¹' Ioi a) := hopen.measure_pos volume ⟨x, hgt⟩
  have hzero : volume (f ⁻¹' Ioi a) = 0 := by
    apply measure_mono_null (t := {x | ¬f x ≤ a}) ?_ (ae_iff.mp hbound)
    intro y hy
    exact not_le_of_gt hy
  exact hpos.ne' hzero

theorem newtonianPotential_le_one_of_ae_toReal_le
    (d : ℕ) (hd : 3 ≤ d) (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    (K : Set (Euclidean d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    (hbound : ∀ᵐ x ∂volume, (newtonianPotential d μ x).toReal ≤ 1) :
    ∀ x, newtonianPotential d μ x ≤ 1 := by
  apply lowerSemicontinuous_le_of_ae_volume_le (lowerSemicontinuous_newtonianPotential d hd μ)
  filter_upwards [hbound, ae_newtonianPotential_ne_top_of_compact_source d hd μ K hK hμ]
    with x hx hfin
  have h := ENNReal.ofReal_le_ofReal hx
  simpa only [ENNReal.ofReal_toReal hfin, ENNReal.ofReal_one] using h

theorem newtonianEnergy_le_mass_of_potential_le_one
    (d : ℕ) (μ : Measure (Euclidean d)) [SFinite μ]
    (hbound : ∀ x, newtonianPotential d μ x ≤ 1) :
    newtonianEnergy d μ ≤ μ univ := by
  rw [newtonianEnergy_eq_lintegral_potential]
  calc
    (∫⁻ x, newtonianPotential d μ x ∂μ) ≤ ∫⁻ _x, (1 : ℝ≥0∞) ∂μ := lintegral_mono hbound
    _ = μ univ := by simp

end HarmonicMeasure.Potential

