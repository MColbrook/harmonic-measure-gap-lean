module

public import C2HarmonicMean
public import Mathlib.Topology.Connected.Clopen

@[expose] public section


/-! Actual C2 zero-time harmonic positivity. A nonnegative C2 harmonic
function which vanishes at one point vanishes on a neighborhood by local
mean values. Connectedness propagates this, and a nonzero compactly supported
moment (the source flux test) rules out the zero function. -/
noncomputable section
open Filter MeasureTheory Set
open PDE
open scoped ENNReal Topology
namespace HarmonicMeasure.Annular

theorem C2_nonnegative_harmonic_point_le_center {d : ℕ} (hd : 2≤d)
    (H : Vec d → ℝ) (x : Vec d) (R : ℝ) (hR : 0<R)
    (hH : ContDiffOn ℝ 2 H (euclideanBall x (2*R)))
    (hharm : ∀ z∈euclideanBall x (2*R),euclideanCoordLaplacian H z=0)
    (hpos : ∀ z∈euclideanBall x (2*R),0≤H z)
    (y : Vec d) (hy : y∈euclideanClosedBall x (R/2)) :
    H y≤(4 : ℝ)^d*H x := by
  have hyn : vecEuclideanNorm (y-x)≤R/2 :=
    (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)).mp hy
  have hOuter : euclideanBall y (R/2)⊆euclideanBall x (2*R) := by
    apply euclideanBall_subset_of_center_norm_add_le (by positivity) (by positivity)
    linarith
  have hSmall : euclideanBall y (R/4)⊆euclideanBall x R := by
    apply euclideanBall_subset_of_center_norm_add_le (by positivity) hR
    linarith
  have hBig : euclideanBall x R⊆euclideanBall x (2*R) :=
    euclideanBall_mono hR.le (by linarith)
  have hMeanY : integralAverage (euclideanBall y (R/4)) H=H y :=
    local_C2_harmonic_mean hd (hH.mono hOuter)
      (fun z hz => hharm z (hOuter hz)) (by positivity) (by linarith)
  have hMeanX : integralAverage (euclideanBall x R) H=H x :=
    local_C2_harmonic_mean hd hH hharm hR (by linarith)
  have hi := local_continuous_integrable_ball H x (2*R) R hR.le (by linarith) hH.continuousOn
  have h := ballAverage_le_of_subset H x y R (R/4) hR (by positivity) hSmall hi
    (fun z hz => hpos z (hBig hz))
  rw [hMeanY,hMeanX] at h
  have he : R/(R/4)=(4 : ℝ) := by field_simp
  simpa only [he] using h

theorem C2_harmonic_zero_neighborhood {d : ℕ} (hd : 2≤d) (H : Vec d → ℝ)
    (D : Set (Vec d)) (hD : IsOpen D) (hH : ContDiffOn ℝ 2 H D)
    (hharm : ∀ z∈D,euclideanCoordLaplacian H z=0) (hpos : ∀ z∈D,0≤H z)
    (x : Vec d) (hx : x∈D) (hzero : H x=0) :
    ∃ r : ℝ,0<r ∧ euclideanBall x r⊆D ∧ EqOn H (fun _ => 0) (euclideanBall x r) := by
  obtain ⟨ε,hε,hεD⟩ := Metric.isOpen_iff.mp hD x hx
  have hsub : euclideanBall x ε⊆D := (euclideanBall_subset_supBall hε).trans hεD
  have he : 2*(ε/2)=ε := by ring
  have hLocal : ContDiffOn ℝ 2 H (euclideanBall x (2*(ε/2))) := by
    rw [he]
    exact hH.mono hsub
  have hLocalHarm : ∀ z∈euclideanBall x (2*(ε/2)),euclideanCoordLaplacian H z=0 := by
    rw [he]
    exact fun z hz => hharm z (hsub hz)
  have hLocalPos : ∀ z∈euclideanBall x (2*(ε/2)),0≤H z := by
    rw [he]
    exact fun z hz => hpos z (hsub hz)
  have hSmall : euclideanBall x (ε/4)⊆D :=
    (euclideanBall_mono (by positivity) (by linarith)).trans hsub
  refine ⟨ε/4,by positivity,hSmall,?_⟩
  intro y hy
  have hyn : vecEuclideanNorm (y-x)<ε/4 :=
    (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mp hy
  have hyClosed : y∈euclideanClosedBall x ((ε/2)/2) := by
    apply (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)).mpr
    linarith
  have h := C2_nonnegative_harmonic_point_le_center hd H x (ε/2) (by positivity)
    hLocal hLocalHarm hLocalPos y hyClosed
  rw [hzero,mul_zero] at h
  exact le_antisymm h (hpos y (hSmall hy))

theorem C2_harmonic_zero_everywhere_of_connected {d : ℕ} (hd : 2≤d) (H : Vec d → ℝ)
    (D : Set (Vec d)) (hD : IsOpen D) (hcon : IsPreconnected D)
    (hH : ContDiffOn ℝ 2 H D)
    (hharm : ∀ z∈D,euclideanCoordLaplacian H z=0) (hpos : ∀ z∈D,0≤H z)
    (x : Vec d) (hx : x∈D) (hzero : H x=0) : EqOn H (fun _ => 0) D := by
  letI : PreconnectedSpace D := Subtype.preconnectedSpace hcon
  let Z : Set D := {z | H z=0}
  have hc : Continuous (fun z : D => H z) :=
    continuousOn_iff_continuous_domRestrict.mp hH.continuousOn
  have hClosed : IsClosed Z := isClosed_eq hc continuous_const
  have hOpen : IsOpen Z := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨r,hr,hsub,hZero⟩ := C2_harmonic_zero_neighborhood hd H D hD hH hharm hpos z z.property hz
    have hn : (Subtype.val ⁻¹' euclideanBall (z : Vec d) r : Set D)∈𝓝 z :=
      ((isOpen_euclideanBall (z : Vec d) r).preimage continuous_subtype_val).mem_nhds
        (center_mem_euclideanBall (z : Vec d) hr)
    exact mem_of_superset hn (fun y hy => hZero hy)
  have he : Z=univ := (show IsClopen Z from ⟨hClosed,hOpen⟩).eq_univ
    ⟨⟨x,hx⟩,hzero⟩
  intro y hy
  have : (⟨y,hy⟩ : D)∈Z := by rw [he];trivial
  exact this

theorem C2_harmonic_strict_positive_of_nonzero_moment {d : ℕ} (hd : 2≤d)
    (H : Vec d → ℝ) (D K : Set (Vec d)) (hD : IsOpen D) (hcon : IsPreconnected D)
    (hK : MeasurableSet K) (hKD : K⊆D) (hH : ContDiffOn ℝ 2 H D)
    (hharm : ∀ z∈D,euclideanCoordLaplacian H z=0) (hpos : ∀ z∈D,0≤H z)
    (q : Vec d → ℝ) (hFlux : (∫ x in K,H x*q x)≠0) :
    ∀ x∈D,0<H x := by
  intro x hx
  by_contra hp
  have hx0 : H x=0 := le_antisymm (le_of_not_gt hp) (hpos x hx)
  have hz := C2_harmonic_zero_everywhere_of_connected hd H D hD hcon hH hharm hpos x hx hx0
  apply hFlux
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem hK] with z hzk
  rw [hz (hKD hzk),zero_mul]
  rfl

end HarmonicMeasure.Annular
