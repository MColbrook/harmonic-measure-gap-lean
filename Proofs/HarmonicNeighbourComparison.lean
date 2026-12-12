module

public import LocalHarmonicComparison
public import CompactHarnackChain

@[expose] public section


/-! True local-to-compact harmonic comparison with a constant chosen before
all nonnegative smooth harmonic functions. The source ball, centre and radius
are arbitrary. All local estimates come from the checked mean-value proof. -/
noncomputable section
open Filter Set MeasureTheory Metric InnerProductSpace PDE
open scoped ENNReal NNReal Topology ContDiff Laplacian
namespace HarmonicMeasure.Annular
open Potential
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

theorem nonnegative_harmonic_nearby_comparison {d : ℕ} (hd : 0<d)
    (H : Euclidean d → ℝ) (c : Euclidean d) (r : ℝ) (hr : 0<r)
    (hH : ContDiffOn ℝ (⊤ : ℕ∞) H (ball c (2*r)))
    (hharm : ∀ z∈ball c (2*r),Δ H z=0)
    (hpos : ∀ z∈ball c (2*r),0≤H z)
    (y : Euclidean d) (hy : y∈ball c (r/2)) :
    H y≤(28 : ℝ)^d*H c ∧ H c≤(28 : ℝ)^d*H y := by
  let F : Euclidean d → ℝ := fun z => H (c+r • z)
  have hMaps : MapsTo (fun z : Euclidean d => c+r • z) (ball 0 2) (ball c (2*r)) := by
    intro z hz
    have hzN : ‖z‖<2 := by simpa only [mem_ball,dist_zero_right] using hz
    have he : c+r • z-c=r • z := by abel
    simp only [mem_ball,dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    simpa only [mul_comm r 2] using mul_lt_mul_of_pos_left hzN hr
  have hAff : ContDiff ℝ (⊤ : ℕ∞) (fun z : Euclidean d => c+r • z) := by fun_prop
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) F (ball 0 2) :=
    hH.comp hAff.contDiffOn hMaps
  have hLap (z : Euclidean d) (hz : z∈ball (0 : Euclidean d) 2) : Δ F z=0 := by
    rw [laplacian_homothety_at d H c r hr.ne',hharm _ (hMaps hz),mul_zero]
  have hPos (z : Euclidean d) (hz : z∈ball (0 : Euclidean d) 2) : 0≤F z := hpos _ (hMaps hz)
  let z : Euclidean d := r⁻¹ • (y-c)
  have hyN : ‖y-c‖<r/2 := by simpa only [mem_ball,dist_eq_norm] using hy
  have hzN : ‖z‖≤(1/2 : ℝ) := by
    calc
      ‖z‖=‖y-c‖/r := by
        dsimp only [z]
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
        ring
      _≤1/2 := (div_le_iff₀ hr).mpr (by linarith)
  have hzHalf : z∈closedBall (0 : Euclidean d) (1/2) := by
    simpa only [mem_closedBall,dist_zero_right] using hzN
  have hzBig : z∈closedBall (0 : Euclidean d) (3/2) :=
    closedBall_subset_closedBall (by norm_num) hzHalf
  have h0Half : (0 : Euclidean d)∈closedBall 0 (1/2 : ℝ) := by simp
  have h0Big : (0 : Euclidean d)∈closedBall 0 (3/2 : ℝ) := by norm_num
  have hFz : F z=H y := by
    dsimp only [F,z]
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
    congr 1
    abel
  have hF0 : F 0=H c := by simp only [F,smul_zero,add_zero]
  constructor
  · simpa only [hFz,hF0] using nonnegative_hilbert_harmonic_harnack hd F hF hLap hPos 0 z h0Half hzBig
  · simpa only [hFz,hF0] using nonnegative_hilbert_harmonic_harnack hd F hF hLap hPos z 0 hzHalf h0Big

theorem compact_harmonic_family_comparison {d : ℕ} {J : Type*} (hd : 0<d)
    (K V : Set (Euclidean d)) (hK : IsCompact K) (hConn : IsConnected K)
    (hV : IsOpen V) (hKV : K⊆V) (f : J → Euclidean d → ℝ)
    (hF : ∀ j,ContDiffOn ℝ (⊤ : ℕ∞) (f j) V)
    (hLap : ∀ j,∀ z∈V,Δ (f j) z=0) (hPos : ∀ j,∀ z∈V,0≤f j z) :
    ∃ D : ℝ,1≤D ∧ ∀ j : J,∀ x∈K,∀ y∈K,f j x≤D*f j y := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : ConnectedSpace K := Subtype.connectedSpace hConn
  let g : J → K → ℝ := fun j x => f j x
  have hgPos (j : J) (x : K) : 0≤g j x := hPos j x (hKV x.property)
  have hgLocal (x : K) : ∃ U : Set K,IsOpen U ∧ x∈U ∧ ∃ C : ℝ,1≤C ∧
      ∀ y∈U,∀ j : J,g j y≤C*g j x ∧ g j x≤C*g j y := by
    obtain ⟨a,ha,hBall⟩ := Metric.isOpen_iff.mp hV x (hKV x.property)
    let r : ℝ := a/2
    have hr : 0<r := by dsimp only [r];positivity
    let U : Set K := Subtype.val ⁻¹' ball x (r/2)
    refine ⟨U,isOpen_ball.preimage continuous_subtype_val,by change dist (x : Euclidean d) x<r/2;rw [dist_self];positivity,
      (28 : ℝ)^d,one_le_pow₀ (by norm_num),?_⟩
    intro y hy j
    have hSub : ball (x : Euclidean d) (2*r)⊆V := by
      have he : 2*r=a := by dsimp only [r];ring
      rw [he]
      exact hBall
    exact nonnegative_harmonic_nearby_comparison hd (f j) x r hr ((hF j).mono hSub)
      (fun z hz => hLap j z (hSub hz)) (fun z hz => hPos j z (hSub hz)) y hy
  obtain ⟨D,hD,hAll⟩ := uniform_compact_comparison_of_local g hgPos hgLocal
  refine ⟨D,hD,?_⟩
  intro j x hx y hy
  exact hAll j ⟨x,hx⟩ ⟨y,hy⟩

end HarmonicMeasure.Annular
