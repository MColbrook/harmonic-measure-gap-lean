module

public import BrownianPotentialExcessive
public import NewtonianCanonical

@[expose] public section


/-! Actual hitting laws of compact sets have finite normalized Newtonian
energy when started outside the set. This follows from proved exit-law
potential domination and the actual positive distance to a closed set.
Consequently the law misses every literal zero-energy-capacity exceptional
set, and lands at potential one for the canonical capacitary source.
Neither its total mass nor its equality with equilibrium measure is yet
identified by these statements. -/

noncomputable section
open Set Filter MeasureTheory
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ENNReal

namespace HarmonicMeasure.Heat

theorem brownianExitLaw_carried_closed (d : ℕ) (K : Set (Ambient d))
    (hK : IsClosed K) {x : Ambient d} (hx : x ∉ K) :
    brownianExitLaw d Kᶜ hK.isOpen_compl x Kᶜ = 0 := by
  have hfront : frontier Kᶜ ⊆ K := by
    rw [frontier_compl]
    exact frontier_subset_iff_isClosed.mpr hK
  exact measure_mono_null (compl_subset_compl.mpr hfront)
    (brownianExitLaw_compl_frontier d Kᶜ hK.isOpen_compl hx)

theorem brownianExitLaw_finite_newtonianEnergy (d : ℕ) (hd : 3 ≤ d)
    (K : Set (Ambient d)) (hK : IsClosed K) {x : Ambient d} (hx : x ∉ K) :
    newtonianEnergy d (brownianExitLaw d Kᶜ hK.isOpen_compl x) ≠ ⊤ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hK.isOpen_compl x hx
  let ν := brownianExitLaw d Kᶜ hK.isOpen_compl x
  let C := newtonianCoefficient d / (ENNReal.ofReal r) ^ (d - 2)
  have hC : C ≠ ⊤ := by
    exact ENNReal.mul_ne_top (newtonianCoefficient_ne_top d hd)
      (ENNReal.inv_ne_top.mpr (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr).ne'))
  have hkernel (y : Ambient d) (hy : y ∈ K) : newtonianKernel d y x ≤ C := by
    have hrdist : r ≤ ‖y - x‖ := by
      by_contra hn
      have hymem : y ∈ Metric.ball x r := by
        rw [Metric.mem_ball, dist_eq_norm]
        exact lt_of_not_ge hn
      exact (hball hymem) hy
    rw [newtonianKernel_eq]
    exact mul_le_mul' le_rfl (ENNReal.inv_le_inv.mpr
      (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hrdist) (d - 2)))
  have hνK : ν Kᶜ = 0 := brownianExitLaw_carried_closed d K hK hx
  have henergy : newtonianEnergy d ν ≤ C * ν univ := by
    rw [newtonianEnergy_eq_lintegral_potential]
    calc
      _ ≤ ∫⁻ _y, C ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [ae_iff.mpr hνK] with y hy
        exact (newtonianPotential_brownianExitLaw_le_kernel d hd Kᶜ hK.isOpen_compl x y).trans
          (hkernel y hy)
      _ = _ := lintegral_const C
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hC (measure_ne_top ν univ)) henergy

theorem brownianExitLaw_polar_zero (d : ℕ) (hd : 3 ≤ d)
    (K : Set (Ambient d)) (hK : IsClosed K) {x : Ambient d} (hx : x ∉ K)
    (B : Set (Ambient d)) (hB : MeasurableSet B) (hcap : newtonianCapacityOn d B = 0) :
    brownianExitLaw d Kᶜ hK.isOpen_compl x B = 0 :=
  finiteNewtonianEnergy_measure_polar_zero d _
    (brownianExitLaw_finite_newtonianEnergy d hd K hK hx) B hB hcap

theorem brownianExitLaw_ae_canonical_contact (d : ℕ) (hd : 3 ≤ d)
    (K : Set (Ambient d)) (hK : IsCompact K) {x : Ambient d} (hx : x ∉ K) :
    ∀ᵐ y ∂brownianExitLaw d Kᶜ hK.isClosed.isOpen_compl x,
      newtonianPotential d (canonicalCapacitaryMeasure d hd K hK) y = 1 := by
  obtain ⟨g, hfinite, _hregular, _hs, _hmassEnergy, _hmass, _hmassVar, _hU,
    _hI, _hcontact, hpolar, _hIfin, _hUlp, _hg, _hgi, _hloc, _hw, _hsource, _happrox⟩ :=
    canonicalCapacitaryMeasure_source_data d hd K hK
  letI : IsFiniteMeasure (canonicalCapacitaryMeasure d hd K hK) := hfinite
  exact finiteEnergy_carried_measure_ae_contact_of_polar_contact d K hK.measurableSet
    (canonicalCapacitaryMeasure d hd K hK)
    (brownianExitLaw d Kᶜ hK.isClosed.isOpen_compl x)
    (brownianExitLaw_carried_closed d K hK.isClosed hx)
    (brownianExitLaw_finite_newtonianEnergy d hd K hK.isClosed hx) hpolar


end HarmonicMeasure.Heat
