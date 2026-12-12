module

public import GeometricSelfSimilarBounds
public import AnnularHomothety
public import FiniteBallExterior
public import HarmonicMeasure.SelfSimilarGeometry
public import Mathlib.Data.List.OfFn

@[expose] public section


/-!
Geometry of the exterior of a separated homothetic attractor. Coding, separation and radial retraction around a finite family of balls give paths in the complement.
-/
noncomputable section
open Set Function Metric Filter
open scoped NNReal ENNReal Topology
namespace HarmonicMeasure.SelfSimilar.SimilaritySystem
open HarmonicMeasure.Potential
variable {I : Type*} [Fintype I] [Nonempty I]
  [TopologicalSpace I] [DiscreteTopology I] [MeasurableSpace I] [BorelSpace I]
variable {d : ℕ} [NeZero d]
variable (S : SimilaritySystem I (Euclidean d))
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

/-- Same-level actual cylinders of a separated scheme are disjoint. -/
theorem cylinderSet_disjoint_of_length_eq {n : ℕ} {u v : List I}
    (hu : u.length=n) (hv : v.length=n) (hne : u≠v) :
    Disjoint (S.cylinderSet u) (S.cylinderSet v) := by
  induction n generalizing u v with
  | zero =>
    have hu0 : u=[] := List.length_eq_zero_iff.mp hu
    have hv0 : v=[] := List.length_eq_zero_iff.mp hv
    exact (hne (hu0.trans hv0.symm)).elim
  | succ n ih =>
    cases u with
    | nil => simp at hu
    | cons i u =>
      cases v with
      | nil => simp at hv
      | cons j v =>
        have hu' : u.length=n := by simpa using hu
        have hv' : v.length=n := by simpa using hv
        by_cases huv : u=v
        · subst v
          have hij : i≠j := fun h => hne (by cases h; rfl)
          exact S.cylinderSet_disjoint u hij
        · exact (ih hu' hv' huv).mono (S.cylinderSet_antitone u i)
            (S.cylinderSet_antitone v j)

/-- A radius-one word ball lies inside the actual radius-two carrier cylinder. -/
theorem word_closedBall_subset_cylinder
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Euclidean d) 2 ⊆ S.carrier) (w : List I) :
    closedBall (S.wordMap w 0) (S.wordRatio w : ℝ) ⊆ S.cylinderSet w := by
  let r : ℝ := S.wordRatio w
  have hr : 0<r := by
    dsimp [r]
    rw [←S.wordMap_ratio]
    exact_mod_cast Dilation.ratio_pos (S.wordMap w)
  intro x hx
  have hx' : ‖x-S.wordMap w 0‖≤r := by
    simpa only [mem_closedBall,dist_eq_norm] using hx
  have hy : ‖r⁻¹ • (x-S.wordMap w 0)‖≤1 := by
    calc
      _ = r⁻¹*‖x-S.wordMap w 0‖ := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
      _ ≤ r⁻¹*r := mul_le_mul_of_nonneg_left hx' (inv_nonneg.mpr hr.le)
      _ = 1 := inv_mul_cancel₀ hr.ne'
  refine ⟨r⁻¹ • (x-S.wordMap w 0),hB (mem_ball_zero_iff.mpr (hy.trans_lt (by norm_num))),?_⟩
  rw [HarmonicMeasure.Annular.wordMap_homothety d S hHom w]
  change S.wordMap w 0+r • (r⁻¹ • (x-S.wordMap w 0))=x
  rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul,add_sub_cancel]

end HarmonicMeasure.SelfSimilar.SimilaritySystem
