module

public import CoordinateOperatorBound

@[expose] public section


/-! Literal uniform bounds on every coordinate jet of order at most three,
from actual harmonicity and an actual zeroth-order bound on a larger ball. -/
noncomputable section
open Filter Set PDE
open scoped Topology
namespace HarmonicMeasure.Annular

def harmonicCoordinateJetBound (d : ℕ) (M : ℝ) : ℝ :=
  ∑ k : Fin 4,(harmonicKernelDerivConst d*(k.val : ℝ)/(1/16))^k.val*M

theorem harmonicCoordinateJetBound_nonneg (d : ℕ) (M : ℝ) (hM : 0≤M) :
    0≤harmonicCoordinateJetBound d M := by
  apply Finset.sum_nonneg
  intro k _
  exact mul_nonneg (pow_nonneg (div_nonneg
    (mul_nonneg harmonicKernelDerivConst_nonneg (Nat.cast_nonneg _)) (by norm_num)) _) hM

theorem harmonicCoordinateJet_term_le (d : ℕ) (M : ℝ) (hM : 0≤M) (m : ℕ) (hm : m≤3) :
    (harmonicKernelDerivConst d*(m : ℝ)/(1/16))^m*M≤harmonicCoordinateJetBound d M := by
  change (fun k : Fin 4 => (harmonicKernelDerivConst d*(k.val : ℝ)/(1/16))^k.val*M)
    ⟨m,by omega⟩≤∑ k : Fin 4,(harmonicKernelDerivConst d*(k.val : ℝ)/(1/16))^k.val*M
  refine Finset.single_le_sum (s := Finset.univ)
    (f := fun k : Fin 4 => (harmonicKernelDerivConst d*(k.val : ℝ)/(1/16))^k.val*M)
    (a := ⟨m,by omega⟩) ?_ (Finset.mem_univ _)
  intro k _
  exact mul_nonneg (pow_nonneg (div_nonneg
    (mul_nonneg harmonicKernelDerivConst_nonneg (Nat.cast_nonneg _)) (by norm_num)) _) hM

theorem harmonic_coordinate_derivatives_le {d : ℕ} (hd : 0<d) (v : Vec d → ℝ)
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (euclideanBall 0 2))
    (hharm : ∀ z∈euclideanBall (0 : Vec d) 2,euclideanCoordLaplacian v z=0)
    (M : ℝ) (hM : 0≤M) (hvM : ∀ z∈euclideanClosedBall (0 : Vec d) (3/2),|v z|≤M)
    (x : Vec d) (hx : x∈euclideanClosedBall (0 : Vec d) (11/8))
    (m : ℕ) (hm : m≤3) (ι : Fin m → Fin d) :
    |iteratedCoordDeriv m ι v x|≤harmonicCoordinateJetBound d M := by
  have hxn : vecEuclideanNorm (x-0)≤11/8 :=
    (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by norm_num)).mp hx
  have hNear : euclideanBall x (1/8)⊆euclideanBall (0 : Vec d) (3/2) := by
    apply euclideanBall_subset_of_center_norm_add_le (by norm_num) (by norm_num)
    linarith
  have hOuter : euclideanBall x (1/8)⊆euclideanBall (0 : Vec d) 2 :=
    hNear.trans (euclideanBall_mono (by norm_num) (by norm_num))
  have hClosed : euclideanClosedBall x (1/16)⊆euclideanClosedBall (0 : Vec d) (3/2) :=
    ((euclideanClosedBall_subset_euclideanBall (by norm_num) (by norm_num)).trans hNear).trans
      (euclideanBall_subset_euclideanClosedBall _ _)
  have hTerm := harmonicCoordinateJet_term_le d M hM m hm
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · have hxM : x∈euclideanClosedBall (0 : Vec d) (3/2) :=
      (euclideanClosedBall_subset_euclideanBall (by norm_num) (by norm_num) hx) |>
        (euclideanBall_subset_euclideanClosedBall _ _)
    simpa only [iteratedCoordDeriv,Nat.cast_zero,mul_zero,zero_div,pow_zero,one_mul] using
      (hvM x hxM).trans (by simpa using hTerm)
  · exact (abs_iteratedCoordDeriv_le_of_harmonicOn hd (hv.mono hOuter)
      (fun z hz => hharm z (hOuter hz)) (by norm_num) (by norm_num)
      (fun z hz => hvM z (hClosed hz)) m hmpos ι).trans hTerm

theorem harmonic_secondJet_norm_le {d : ℕ} (hd : 0<d) (v : Vec d → ℝ)
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (euclideanBall 0 2))
    (hharm : ∀ z∈euclideanBall (0 : Vec d) 2,euclideanCoordLaplacian v z=0)
    (M : ℝ) (hM : 0≤M) (hvM : ∀ z∈euclideanClosedBall (0 : Vec d) (3/2),|v z|≤M)
    (x : Vec d) (hx : x∈euclideanClosedBall (0 : Vec d) (11/8)) :
    ‖coordinateSecondJet v x‖≤harmonicCoordinateJetBound d M := by
  apply (pi_norm_le_iff_of_nonneg (harmonicCoordinateJetBound_nonneg d M hM)).mpr
  intro k
  rw [Real.norm_eq_abs]
  exact harmonic_coordinate_derivatives_le hd v hv hharm M hM hvM x hx k.1.val (by omega) k.2

theorem harmonic_secondJet_fderiv_norm_le {d : ℕ} (hd : 0<d) (v : Vec d → ℝ)
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (euclideanBall 0 2))
    (hharm : ∀ z∈euclideanBall (0 : Vec d) 2,euclideanCoordLaplacian v z=0)
    (M : ℝ) (hM : 0≤M) (hvM : ∀ z∈euclideanClosedBall (0 : Vec d) (3/2),|v z|≤M)
    (x : Vec d) (hx : x∈euclideanClosedBall (0 : Vec d) (11/8)) :
    ‖fderiv ℝ (coordinateSecondJet v) x‖≤(d : ℝ)*harmonicCoordinateJetBound d M := by
  have hx2 : x∈euclideanBall (0 : Vec d) 2 :=
    euclideanClosedBall_subset_euclideanBall (by norm_num) (by norm_num) hx
  have hdif : DifferentiableAt ℝ (coordinateSecondJet v) x :=
    (((coordinateSecondJet_contDiffOn v _ (isOpen_euclideanBall _ _) hv) x hx2).contDiffAt
      ((isOpen_euclideanBall _ _).mem_nhds hx2)).differentiableAt (by simp)
  apply native_operator_norm_le _ _ (harmonicCoordinateJetBound_nonneg d M hM)
  intro j k
  have he : fderiv ℝ (fun y => coordinateSecondJet v y k) x (basisVec j)=
      (fderiv ℝ (coordinateSecondJet v) x (basisVec j)) k := by
    rw [fderiv_apply hdif k]
    rfl
  rw [←he]
  change |euclideanCoordDeriv j (iteratedCoordDeriv k.1.val k.2 v) x|≤_
  rw [←iteratedCoordDeriv_cons v k.2 j]
  exact harmonic_coordinate_derivatives_le hd v hv hharm M hM hvM x hx (k.1.val+1) (by omega) _

end HarmonicMeasure.Annular
