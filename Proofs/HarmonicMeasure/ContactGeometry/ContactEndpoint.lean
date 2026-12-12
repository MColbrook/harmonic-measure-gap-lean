module

public import HarmonicMeasure.ContactGeometry.ContactRadius

@[expose] public section


/-! The maximal radius really describes the entire positive contact interval,
including a finite positive endpoint. Interior contact sets are measurable.
-/
noncomputable section
open MeasureTheory Set Filter
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace ENNReal

namespace HarmonicMeasure.Contact

theorem ofReal_strict_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ENNReal.ofReal a < ENNReal.ofReal b := by
  apply lt_of_not_ge
  intro hle
  have hreal := ENNReal.toReal_mono (by simp : ENNReal.ofReal a ≠ ⊤) hle
  rw [ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal (ha.trans hab.le)] at hreal
  linarith

theorem lt_maximalContactRadius_iff (d : ℕ) (v : Ambient d → ℝ) (x : Ambient d)
    (r : ℝ) (hr : 0 ≤ r) :
    ENNReal.ofReal r < maximalContactRadius d v x ↔
      ∃ R : ℝ, r < R ∧ R ∈ contactRadii d v x := by
  classical
  constructor
  · intro hlt
    rw [maximalContactRadius, lt_iSup_iff] at hlt
    obtain ⟨q, hq⟩ := hlt
    by_cases hC : (q : ℝ) ∈ contactRadii d v x
    · rw [if_pos hC] at hq
      refine ⟨(q : ℝ), ?_, hC⟩
      exact lt_of_not_ge (fun h => not_lt_of_ge (ENNReal.ofReal_le_ofReal h) hq)
    · simp [hC] at hq
  · rintro ⟨R, hrR, hR⟩
    exact (ofReal_strict_of_nonneg hr hrR).trans_le (contactRadius_le_maximal d v x R hR)

theorem contact_of_lt_maximal (d : ℕ) (v : Ambient d → ℝ) (x : Ambient d)
    (r : ℝ) (hr : 0 < r) (hmax : ENNReal.ofReal r < maximalContactRadius d v x) :
    r ∈ contactRadii d v x := by
  obtain ⟨R, hrR, hR⟩ := (lt_maximalContactRadius_iff d v x r hr.le).mp hmax
  exact contactRadii_downward_closed d v x hR hr hrR.le

theorem contact_of_le_maximal (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (x : Ambient d) (r : ℝ) (hr : 0 < r)
    (hmax : ENNReal.ofReal r ≤ maximalContactRadius d v x) :
    r ∈ contactRadii d v x := by
  have hPar : ContinuousAt (fun s : ℝ => (s, contactMap d v s x)) r := by
    unfold contactMap
    fun_prop
  have hQ : Tendsto (fun p : ℝ × Ambient d => ballMaximum d v p.1 p.2)
      (𝓝 (r, contactMap d v r x)) (𝓝 (ballMaximum d v r (contactMap d v r x))) :=
    (ballMaximum_joint_continuousAt d v hv r hr (contactMap d v r x)).tendsto
  have hT := hQ.comp hPar.tendsto
  have hF : ContinuousAt (fun s : ℝ => ballMaximum d v s (contactMap d v s x)) r := by
    convert! hT using 1
  have hPos : ∀ᶠ s in 𝓝[<] r, 0 < s :=
    (show ∀ᶠ s : ℝ in 𝓝 r, 0 < s from Ioi_mem_nhds hr).filter_mono inf_le_left
  have hEq : (fun s : ℝ => ballMaximum d v s (contactMap d v s x)) =ᶠ[𝓝[<] r] (fun _ => v x) := by
    filter_upwards [hPos, self_mem_nhdsWithin] with s hs hsr
    have hsMax : ENNReal.ofReal s < maximalContactRadius d v x :=
      (ofReal_strict_of_nonneg hs.le hsr).trans_le hmax
    exact (mem_contactRadii_iff_ballMaximum d v hv.continuous x s hs).mp
      (contact_of_lt_maximal d v x s hs hsMax)
  have hLim : Tendsto (fun s : ℝ => ballMaximum d v s (contactMap d v s x)) (𝓝[<] r) (𝓝 (v x)) :=
    tendsto_const_nhds.congr' hEq.symm
  have hReal := hF.tendsto.mono_left (show 𝓝[<] r ≤ 𝓝 r from inf_le_left)
  exact (mem_contactRadii_iff_ballMaximum d v hv.continuous x r hr).mpr
    (tendsto_nhds_unique hReal hLim)

theorem mem_contactRadii_iff_le_maximal (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (x : Ambient d) (r : ℝ) (hr : 0 < r) :
    r ∈ contactRadii d v x ↔ ENNReal.ofReal r ≤ maximalContactRadius d v x :=
  ⟨contactRadius_le_maximal d v x r, contact_of_le_maximal d v hv x r hr⟩

theorem interiorContactSet_eq (d : ℕ) (v : Ambient d → ℝ) (r : ℝ) (hr : 0 ≤ r) :
    interiorContactSet d v r = {x | gradient v x ≠ 0 ∧ ENNReal.ofReal r < maximalContactRadius d v x} := by
  ext x
  exact and_congr_right (fun _ => (lt_maximalContactRadius_iff d v x r hr).symm)

theorem interiorContactSet_measurable (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (r : ℝ) (hr : 0 ≤ r) : MeasurableSet (interiorContactSet d v r) := by
  rw [interiorContactSet_eq d v r hr]
  exact ((smooth_gradient d v hv).continuous.measurable (measurableSet_singleton (0 : Ambient d))).compl.inter
    (measurableSet_lt measurable_const (maximalContactRadius_measurable d v hv))

end HarmonicMeasure.Contact

