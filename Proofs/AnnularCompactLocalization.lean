module

public import AnnularNeighborhood
public import CompactC3Localization

@[expose] public section


/-! A genuinely constructed common compact localization of every actual
normalized vacancy. Its plateau radius and global C3 bounds are derived
from the actual annular geometry and actual equilibrium source estimates. -/
noncomputable section
open Filter Set MeasureTheory Metric Function
open HarmonicMeasure.SelfSimilar
open scoped ENNReal NNReal Topology ContDiff Laplacian
namespace HarmonicMeasure.Annular
open Potential
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096
variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]
variable (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))

def localizedVacancy (ν : Measure (ℕ → I)) (χ : Euclidean d → ℝ) (w : List I) (y : Euclidean d) : ℝ :=
  χ y*normalizedCylinderVacancy d S ν w y

theorem actual_annular_common_localization (hd : 3≤d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹) :
    ∃ χ : Euclidean d → ℝ,ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ x,0≤χ x ∧ χ x≤1) ∧
      HasCompactSupport χ ∧ ∃ r : ℝ,0<r ∧
        (∀ x∈annularCore d S,∀ y,‖x-y‖<r → χ y=1) ∧ ∃ M : ℝ,0<M ∧
          ∀ w : List I,ν (symbolicCylinder w)≠0 →
            ContDiff ℝ (⊤ : ℕ∞) (localizedVacancy d S ν χ w) ∧
            HasCompactSupport (localizedVacancy d S ν χ w) ∧
            ∀ x,∀ n : ℕ,n≤3 → ‖iteratedFDeriv ℝ n (localizedVacancy d S ν χ w) x‖≤M := by
  obtain ⟨δ,hδ,U,hU,hAU,hUB,hsep⟩ := actual_annular_separated_neighborhood d S hHom hHalf
  have hA := (annularCore_compact_subset d S hHom).1
  have hUC : closure U⊆closedBall (0 : Euclidean d) (11/8) :=
    closure_minimal (hUB.trans ball_subset_closedBall) isClosed_closedBall
  have hUCompact : IsCompact (closure U) :=
    (isCompact_closedBall (0 : Euclidean d) (11/8)).of_isClosed_subset isClosed_closure hUC
  obtain ⟨χ,hχ,hχbounds,hχComp,hχSupp,r,hr,hPlateau⟩ :=
    compact_core_smooth_cutoff (annularCore d S) U hA hU hAU hUCompact
  have hSepClosure : ∀ x∈closure U,∀ y∈S.attractor,2*δ≤‖x-y‖ := by
    intro x hx y hy
    have hClosed : IsClosed {z : Euclidean d | 2*δ≤‖z-y‖} :=
      isClosed_le continuous_const ((continuous_id.sub continuous_const).norm)
    exact (closure_minimal (fun z hz => hsep z hz y hy) hClosed) hx
  have hDis : Disjoint (tsupport χ) S.attractor := by
    apply Set.disjoint_left.mpr
    intro x hx hxK
    have h := hSepClosure x (hχSupp hx) x hxK
    simp only [sub_self,norm_zero] at h
    linarith
  let V : Set (Euclidean d) := ball 0 2\S.attractor
  have hV : IsOpen V := isOpen_ball.sdiff S.attractor_compact.isClosed
  have hSuppV : tsupport χ⊆V := by
    intro x hx
    refine ⟨closedBall_subset_ball (by norm_num) (hUC (hχSupp hx)),?_⟩
    exact fun hxK => (Set.disjoint_left.mp hDis) hx hxK
  obtain ⟨a,ha,hDisThick⟩ := hDis.exists_thickenings hχComp.isCompact S.attractor_compact.isClosed
  let W : Set (Euclidean d) := thickening a (tsupport χ)
  have hW : IsOpen W := isOpen_thickening
  have hBW : tsupport χ⊆W := self_subset_thickening ha _
  have hSepW : ∀ x∈W,∀ y∈S.attractor,2*(a/2)≤‖x-y‖ := by
    intro x hx y hy
    by_contra hNo
    have hxK : x∈thickening a S.attractor := mem_thickening_iff.mpr ⟨y,hy,by
      rw [dist_eq_norm]
      have h := lt_of_not_ge hNo
      linarith⟩
    exact (Set.disjoint_left.mp hDisThick) hx hxK
  obtain ⟨C,hC,hLocal⟩ := actual_Uw_uniform_local_C3_bound d S hd hHom hB hHalf ν hcap hE
    (a/2) (half_pos ha) (tsupport χ) W hχComp.isCompact hW hBW (hχSupp.trans hUC) hSepW
  let J := {w : List I // ν (symbolicCylinder w)≠0}
  obtain ⟨M,hM,hAll⟩ := compact_smooth_cutoff_C3_localization χ hχ hχComp V hV hSuppV
    (fun q : J => normalizedCylinderVacancy d S ν q.val)
    (fun q => actual_Uw_contDiffOn_off_attractor d S hd hHom hB ν hcap hE q.val q.property)
    C hC.le (fun q => hLocal q.val q.property)
  exact ⟨χ,hχ,hχbounds,hχComp,r,hr,hPlateau,M,hM,fun w hp => hAll ⟨w,hp⟩⟩

end HarmonicMeasure.Annular
