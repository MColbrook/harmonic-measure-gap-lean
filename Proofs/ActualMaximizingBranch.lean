module

public import ArgmaxStability

@[expose] public section


/-! A genuine local smooth maximizing branch. The local contact inverse is
identified with all nearby actual maximizers by the proved compact stability
argument. Smoothness of the actual Q follows, not an assumed branch field.
-/
noncomputable section
open Set Filter MeasureTheory
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace

namespace HarmonicMeasure.Contact

theorem active_point_jointContactMap (d : ℕ) (hd : 0 < d) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (r : ℝ) (hr : 0 < r) (y z : Ambient d)
    (hz : z ∈ Metric.closedBall y r) (hzQ : v z = ballMaximum d v r y)
    (htrace : ∀ w, 0 < hessianTrace v w) : jointContactMap d v (r, z) = (r, y) := by
  have hm : IsMaxOn v (Metric.closedBall y r) z := by
    intro w hw
    exact (le_ballMaximum d v hv.continuous r hr.le y w hw).trans_eq hzQ.symm
  obtain ⟨hzS, hg, hout, hcenter⟩ := maximizer_is_genuine_contact d hd v hv r hr y z hz hm
    (fun w _ => htrace w)
  exact Prod.ext rfl hcenter.symm

theorem exists_actual_smooth_maximizing_inverse (m : ℕ) (v : Ambient (m + 1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (p : ℝ × Ambient (m + 1)) (hpos : 0 < v p.2)
    (hr : 0 < p.1) (hx : p.2 ∈ interiorContactSet (m + 1) v p.1)
    (htrace : ∀ z, 0 < hessianTrace v z) :
    ∃ (e : (ℝ × Ambient (m + 1)) ≃L[ℝ] (ℝ × Ambient (m + 1)))
      (ι : (ℝ × Ambient (m + 1)) → (ℝ × Ambient (m + 1))),
      e.toContinuousLinearMap = fderiv ℝ (jointContactMap (m + 1) v) p ∧
      ι (jointContactMap (m + 1) v p) = p ∧
      ContDiffAt ℝ ∞ ι (jointContactMap (m + 1) v p) ∧
      HasFDerivAt ι e.symm.toContinuousLinearMap (jointContactMap (m + 1) v p) ∧
      (∀ᶠ q in 𝓝 (jointContactMap (m + 1) v p), jointContactMap (m + 1) v (ι q) = q) ∧
      (∀ᶠ q in 𝓝 (jointContactMap (m + 1) v p),
        0 < q.1 ∧ (ι q).1 = q.1 ∧
        (ι q).2 ∈ Metric.closedBall q.2 q.1 ∧ v (ι q).2 = ballMaximum (m + 1) v q.1 q.2 ∧
        ∀ z ∈ Metric.closedBall q.2 q.1, v z = ballMaximum (m + 1) v q.1 q.2 → z = (ι q).2) := by
  obtain ⟨e, ι, he, hι, hSmooth, hD, hLeft, hRight⟩ :=
    exists_joint_contact_localInverse m v hv p hpos hr hx htrace
  obtain ⟨U, hUsub, hUopen, hpU⟩ := mem_nhds_iff.mp hLeft
  have hUnique : ∀ z ∈ Metric.closedBall (contactMap (m + 1) v p.1 p.2) p.1,
      v z = ballMaximum (m + 1) v p.1 (contactMap (m + 1) v p.1 p.2) → z = p.2 :=
    interiorContact_unique_active (m + 1) v hv p.1 hr p.2 hx htrace
  have hStable := actual_active_preimage_stability (m + 1) v hv p.1 hr
    (contactMap (m + 1) v p.1 p.2) p.2 hUnique U hUopen hpU
  have hRad : ∀ᶠ q : ℝ × Ambient (m + 1) in 𝓝 (jointContactMap (m + 1) v p), 0 < q.1 :=
    continuous_fst.continuousAt.eventually (Ioi_mem_nhds hr)
  refine ⟨e, ι, he, hι, hSmooth, hD, hRight, ?_⟩
  filter_upwards [hStable, hRad] with q hq hqr
  have hActiveInverse (z : Ambient (m + 1)) (hz : z ∈ Metric.closedBall q.2 q.1)
      (hzQ : v z = ballMaximum (m + 1) v q.1 q.2) : ι q = (q.1, z) := by
    have h := hUsub (hq z hz hzQ)
    change ι (jointContactMap (m + 1) v (q.1, z)) = (q.1, z) at h
    rw [active_point_jointContactMap (m + 1) (by omega) v hv q.1 hqr q.2 z hz hzQ htrace] at h
    exact h
  obtain ⟨z, hz, hzQ, hzM⟩ := ballMaximum_attained (m + 1) v hv.continuous q.1 hqr.le q.2
  have hιz := hActiveInverse z hz hzQ
  refine ⟨hqr, ?_, ?_, ?_, ?_⟩
  · rw [hιz]
  · simpa only [hιz] using hz
  · simpa only [hιz] using hzQ
  · intro w hw hwQ
    have hW := congrArg Prod.snd (hActiveInverse w hw hwQ)
    exact hW.symm

theorem actual_ballMaximum_contDiffAt_of_interior (m : ℕ) (v : Ambient (m + 1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (p : ℝ × Ambient (m + 1)) (hpos : 0 < v p.2)
    (hr : 0 < p.1) (hx : p.2 ∈ interiorContactSet (m + 1) v p.1)
    (htrace : ∀ z, 0 < hessianTrace v z) :
    ContDiffAt ℝ ∞ (fun q : ℝ × Ambient (m + 1) => ballMaximum (m + 1) v q.1 q.2)
      (jointContactMap (m + 1) v p) := by
  obtain ⟨e, ι, he, hι, hSmooth, hD, hRight, hMax⟩ :=
    exists_actual_smooth_maximizing_inverse m v hv p hpos hr hx htrace
  have hSnd : ContDiffAt ℝ ∞ (fun q => (ι q).2) (jointContactMap (m + 1) v p) :=
    contDiffAt_snd.comp _ hSmooth
  have hV : ContDiffAt ℝ ∞ (fun q => v (ι q).2) (jointContactMap (m + 1) v p) :=
    hv.contDiffAt.comp _ hSnd
  have hEq : (fun q : ℝ × Ambient (m + 1) => v (ι q).2) =ᶠ[𝓝 (jointContactMap (m + 1) v p)]
      (fun q => ballMaximum (m + 1) v q.1 q.2) := by
    filter_upwards [hMax] with q hq
    exact hq.2.2.2.1
  exact hV.congr_of_eventuallyEq hEq.symm

end HarmonicMeasure.Contact

