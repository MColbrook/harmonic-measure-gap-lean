module

public import CompactCoreSmoothCutoff
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Topology.Algebra.Support

@[expose] public section


/-! Multiplying the actual locally smooth family by one common smooth
cutoff produces genuinely globally smooth compactly supported functions.
Their global C3 bounds are derived from local family bounds and compactness
of the cutoff support. -/
noncomputable section
open Filter Set Function
open scoped Topology ContDiff
namespace HarmonicMeasure.Annular
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem smooth_localization_contDiff (χ f : E → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (V : Set E) (hV : IsOpen V) (hSupp : tsupport χ⊆V)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f V) : ContDiff ℝ (⊤ : ℕ∞) (fun x => χ x*f x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x∈tsupport χ
  · exact hχ.contDiffAt.mul ((hf x (hSupp hx)).contDiffAt (hV.mem_nhds (hSupp hx)))
  · have he : (fun y => χ y*f y)=ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      change χ y=0 at hy
      simp only [hy,zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq he

theorem compact_smooth_cutoff_C3_localization {ι : Type*}
    (χ : E → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hComp : HasCompactSupport χ)
    (V : Set E) (hV : IsOpen V) (hSupp : tsupport χ⊆V)
    (f : ι → E → ℝ) (hf : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (f i) V)
    (M : ℝ) (hM : 0≤M)
    (hBound : ∀ i x,x∈tsupport χ → ∀ n : ℕ,n≤3 → ‖iteratedFDeriv ℝ n (f i) x‖≤M) :
    ∃ B : ℝ,0<B ∧ ∀ i,ContDiff ℝ (⊤ : ℕ∞) (fun x => χ x*f i x) ∧
      HasCompactSupport (fun x => χ x*f i x) ∧ ∀ x,∀ n : ℕ,n≤3 →
        ‖iteratedFDeriv ℝ n (fun x => χ x*f i x) x‖≤B := by
  have hK : ∀ j : Fin 4,∃ K : ℝ,∀ x∈tsupport χ,‖iteratedFDeriv ℝ j.val χ x‖≤K := by
    intro j
    exact hComp.isCompact.exists_bound_of_continuousOn
      (((hχ.iteratedFDeriv_right (m := ∞) (by simp)).continuous).continuousOn)
  choose K hK using hK
  let S : ℝ := 1+∑ j : Fin 4,|K j|
  have hS : 0<S := by dsimp only [S];positivity
  have hχBound (n : ℕ) (hn : n≤3) (x : E) (hx : x∈tsupport χ) :
      ‖iteratedFDeriv ℝ n χ x‖≤S := by
    let j : Fin 4 := ⟨n,by omega⟩
    have hsingle : |K j|≤∑ j : Fin 4,|K j| := Finset.single_le_sum (f := fun q : Fin 4 => |K q|) (fun q _ => abs_nonneg (K q)) (Finset.mem_univ j)
    exact (hK j x hx).trans ((le_abs_self (K j)).trans (by dsimp only [S];linarith))
  let B : ℝ := 8*S*(M+1)
  have hB : 0<B := by dsimp only [B];positivity
  refine ⟨B,hB,?_⟩
  intro i
  have hG := smooth_localization_contDiff χ (f i) hχ V hV hSupp (hf i)
  have hGSupp : tsupport (fun x => χ x*f i x)⊆tsupport χ := tsupport_mul_subset_left
  refine ⟨hG,hComp.isCompact.of_isClosed_subset isClosed_closure hGSupp,?_⟩
  intro x n hn
  by_cases hx : x∈tsupport χ
  · have hEst := norm_iteratedFDerivWithin_mul_le (hχ.contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) χ V)
      (hf i) hV.uniqueDiffOn (hSupp hx) (by simp : (n : WithTop ℕ∞)≤(∞ : WithTop ℕ∞))
    simp_rw [iteratedFDerivWithin_of_isOpen _ hV (hSupp hx)] at hEst
    have hchoose : (∑ j∈Finset.range (n+1),(n.choose j : ℝ))≤8 := by
      interval_cases n <;> norm_num [Finset.sum_range_succ]
    calc
      ‖iteratedFDeriv ℝ n (fun x => χ x*f i x) x‖≤
          ∑ j∈Finset.range (n+1),(n.choose j : ℝ)*‖iteratedFDeriv ℝ j χ x‖*
            ‖iteratedFDeriv ℝ (n-j) (f i) x‖ := hEst
      _≤∑ j∈Finset.range (n+1),(n.choose j : ℝ)*S*M := by
        apply Finset.sum_le_sum
        intro j hj
        have hj3 : j≤3 := by have h := Finset.mem_range.mp hj;omega
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hχBound j hj3 x hx) (Nat.cast_nonneg _))
          (hBound i x hx (n-j) (by omega)) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hS.le)
      _=(∑ j∈Finset.range (n+1),(n.choose j : ℝ))*S*M := by simp only [Finset.sum_mul,mul_assoc]
      _≤8*S*M := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hchoose hS.le) hM
      _≤B := by dsimp only [B];nlinarith
  · have hz : iteratedFDeriv ℝ n (fun x => χ x*f i x) x=0 := by
      by_contra hNo
      exact hx (hGSupp ((support_iteratedFDeriv_subset (𝕜 := ℝ) n) hNo))
    rw [hz,norm_zero]
    exact hB.le

end HarmonicMeasure.Annular
