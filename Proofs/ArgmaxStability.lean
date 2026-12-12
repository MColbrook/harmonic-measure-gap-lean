module

public import ContactLocalInverse
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section


/-! Stability of actual ball maximizers under parameter perturbation.
The proof projects a closed bad set along the compact normalized unit ball;
there is no assumed continuous maximizer or assumed branch selector.
-/
noncomputable section
open Set Filter MeasureTheory
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace

namespace HarmonicMeasure.Contact

abbrev PositiveParameters (d : ℕ) := {q : ℝ × Ambient d | 0 < q.1}
abbrev UnitDirections (d : ℕ) := {a : Ambient d | a ∈ Metric.closedBall 0 1}

theorem interiorContact_unique_active (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (r : ℝ) (hr : 0 < r) (x : Ambient d)
    (hx : x ∈ interiorContactSet d v r) (htrace : ∀ z, 0 < hessianTrace v z)
    (z : Ambient d) (hz : z ∈ Metric.closedBall (contactMap d v r x) r)
    (heq : v z = ballMaximum d v r (contactMap d v r x)) : z = x := by
  obtain ⟨R, hrR, hR⟩ := hx.2
  have hC := contactRadii_downward_closed d v x hR hr hrR.le
  have hQ : ballMaximum d v r (contactMap d v r x) = v x :=
    ballMaximum_eq_of_isMaxOn d v r _ x hC.2.1 hC.2.2
  by_contra hne
  have hzR := smaller_tangent_ball_punctured_inside d x (normalMap d v x) z
    (unitGradient_norm_eq_one d _ hx.1) r R hr hrR hz hne
  have hs := maximizer_strict_interior d v hv R (x - R • normalMap d v x) x hR.2.2
    (fun z _ => htrace z) z hzR
  rw [hQ] at heq
  linarith

theorem positive_parameter_active_stability (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (q₀ : PositiveParameters d) (x : Ambient d)
    (hUnique : ∀ z ∈ Metric.closedBall q₀.val.2 q₀.val.1,
      v z = ballMaximum d v q₀.val.1 q₀.val.2 → z = x)
    (U : Set (ℝ × Ambient d)) (hU : IsOpen U) (hxU : (q₀.val.1, x) ∈ U) :
    ∀ᶠ q : PositiveParameters d in 𝓝 q₀, ∀ z ∈ Metric.closedBall q.val.2 q.val.1,
      v z = ballMaximum d v q.val.1 q.val.2 → (q.val.1, z) ∈ U := by
  letI : CompactSpace (UnitDirections d) := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Ambient d) (1 : ℝ))
  let C : PositiveParameters d × UnitDirections d → Ambient d :=
    fun p => p.1.val.2 + p.1.val.1 • p.2.val
  let L : PositiveParameters d × UnitDirections d → ℝ × Ambient d :=
    fun p => (p.1.val.1, C p)
  have hC : Continuous C := by dsimp [C]; fun_prop
  have hL : Continuous L := by dsimp [L]; fun_prop
  have hQ : Continuous (fun q : PositiveParameters d => ballMaximum d v q.val.1 q.val.2) := by
    rw [continuous_iff_continuousAt]
    intro q
    have hQT := (ballMaximum_joint_continuousAt d v hv q.val.1 q.property q.val.2).tendsto
    have hVal : Tendsto (fun p : PositiveParameters d => p.val) (𝓝 q) (𝓝 q.val) :=
      continuous_subtype_val.continuousAt
    exact hQT.comp hVal
  let Bad : Set (PositiveParameters d × UnitDirections d) :=
    {p | L p ∉ U ∧ v (C p) = ballMaximum d v p.1.val.1 p.1.val.2}
  have hBad : IsClosed Bad := (hU.isClosed_compl.preimage hL).inter
    (isClosed_eq (hv.continuous.comp hC) (hQ.comp continuous_fst))
  have hProj : IsClosed (Prod.fst '' Bad) := isClosedMap_fst_of_compactSpace Bad hBad
  have hNot : q₀ ∉ Prod.fst '' Bad := by
    rintro ⟨⟨q, a⟩, ha, hq⟩
    change q = q₀ at hq
    subst q
    dsimp [Bad, C, L] at ha
    have haN : ‖a.val‖ ≤ 1 := by
      have hMem : a.val ∈ Metric.closedBall (0 : Ambient d) 1 := a.property
      simpa only [Metric.mem_closedBall, dist_zero_right] using hMem
    have hz := normalized_point_mem_ball d q₀.val.1 q₀.property.le q₀.val.2 a.val haN
    have heq := hUnique _ hz ha.2
    apply ha.1
    simpa only [heq] using hxU
  have hNear : ∀ᶠ q : PositiveParameters d in 𝓝 q₀, q ∉ Prod.fst '' Bad :=
    hProj.isOpen_compl.mem_nhds hNot
  filter_upwards [hNear] with q hq z hz hzQ
  have hqR : 0 < q.val.1 := q.property
  have hzN : ‖z - q.val.2‖ ≤ q.val.1 := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
  have haN : ‖q.val.1⁻¹ • (z - q.val.2)‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hqR)]
    calc
      _ ≤ q.val.1⁻¹ * q.val.1 := mul_le_mul_of_nonneg_left hzN (inv_nonneg.mpr hqR.le)
      _ = 1 := inv_mul_cancel₀ hqR.ne'
  let a : UnitDirections d := ⟨q.val.1⁻¹ • (z - q.val.2), by
    change q.val.1⁻¹ • (z - q.val.2) ∈ Metric.closedBall (0 : Ambient d) 1
    simpa only [Metric.mem_closedBall, dist_zero_right] using haN⟩
  have hPoint : C (q, a) = z := by
    simp only [C, a, smul_smul, mul_inv_cancel₀ hqR.ne', one_smul, add_sub_cancel]
  by_contra hOut
  apply hq
  refine ⟨(q, a), ?_, rfl⟩
  change L (q, a) ∉ U ∧ v (C (q, a)) = ballMaximum d v q.val.1 q.val.2
  simpa only [L, hPoint] using And.intro hOut hzQ

theorem actual_active_preimage_stability (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (r : ℝ) (hr : 0 < r) (y x : Ambient d)
    (hUnique : ∀ z ∈ Metric.closedBall y r, v z = ballMaximum d v r y → z = x)
    (U : Set (ℝ × Ambient d)) (hU : IsOpen U) (hxU : (r, x) ∈ U) :
    ∀ᶠ q : ℝ × Ambient d in 𝓝 (r, y), ∀ z ∈ Metric.closedBall q.2 q.1,
      v z = ballMaximum d v q.1 q.2 → (q.1, z) ∈ U := by
  let q₀ : PositiveParameters d := ⟨(r, y), hr⟩
  let P : ℝ × Ambient d → PositiveParameters d := fun q =>
    ⟨(max (r / 2) q.1, q.2), lt_of_lt_of_le (show 0 < r / 2 by linarith) (le_max_left _ _)⟩
  have hP : Continuous P := by dsimp [P]; fun_prop
  have hP₀ : P (r, y) = q₀ := by
    apply Subtype.ext
    simp only [P, q₀, max_eq_right (by linarith : r / 2 ≤ r)]
  have hPT : Tendsto P (𝓝 (r, y)) (𝓝 q₀) := by
    simpa only [hP₀] using (hP.continuousAt (x := (r, y))).tendsto
  have hNear := hPT.eventually (positive_parameter_active_stability d v hv q₀ x hUnique U hU hxU)
  have hRad : ∀ᶠ q : ℝ × Ambient d in 𝓝 (r, y), r / 2 < q.1 :=
    continuous_fst.continuousAt.eventually (Ioi_mem_nhds (by linarith : r / 2 < r))
  filter_upwards [hNear, hRad] with q hq hqr z hz hzQ
  have hEq : (P q).val = q := by
    apply Prod.ext
    · simp [P, max_eq_right hqr.le]
    · rfl
  have hq' := hq z
  rw [hEq] at hq'
  exact hq' hz hzQ

end HarmonicMeasure.Contact

