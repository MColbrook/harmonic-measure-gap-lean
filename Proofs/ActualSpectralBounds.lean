module

public import ActualEndpointLower

@[expose] public section


/-! A conservative dimension-dependent spectral bound, derived from actual
normalized Hessian entries. It supplies a genuine common finite L on any
region with the natural uniform C2/gradient data. No spectral-bound premise
is added to the geometric theorem. -/
noncomputable section
open Set Filter MeasureTheory Matrix
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace BigOperators
namespace HarmonicMeasure.Contact

theorem hermitian_eigenvalue_abs_le_entries (m : ℕ) {T : Matrix (Fin m) (Fin m) ℝ}
    (hT : T.IsHermitian) (B : ℝ) (hB : 0≤B) (hbound : ∀ i j,|T i j|≤B) (k : Fin m) :
    |hT.eigenvalues k|≤(m : ℝ)^2*B := by
  let w := hT.eigenvectorBasis k
  have hw (i : Fin m) : |w i|≤1 := by
    have h := abs_real_inner_le_norm ((EuclideanSpace.basisFun (Fin m) ℝ) i) w
    simpa [w,EuclideanSpace.inner_single_left] using h
  have he : hT.eigenvalues k=∑ i : Fin m,∑ j : Fin m,w i*T i j*w j := by
    simpa [w,dotProduct,Matrix.mulVec,Finset.mul_sum,mul_assoc] using hT.eigenvalues_eq k
  calc
    _=|∑ i : Fin m,∑ j : Fin m,w i*T i j*w j| := congrArg abs he
    _≤∑ i : Fin m,|∑ j : Fin m,w i*T i j*w j| := Finset.abs_sum_le_sum_abs _ _
    _≤∑ i : Fin m,∑ j : Fin m,|w i*T i j*w j| :=
      Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _≤∑ i : Fin m,∑ j : Fin m,B := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul,abs_mul]
      calc
        _≤(1*B)*1 := mul_le_mul (mul_le_mul (hw i) (hbound i j) (abs_nonneg _) zero_le_one)
          (hw j) (abs_nonneg _) (by positivity)
        _=B := by ring
    _=(m : ℝ)^2*B := by simp;ring

theorem actual_eigenvalues_bound_of_C2_bounds (m : ℕ) (v : Ambient (m+1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (x : Ambient (m+1)) (P b H : ℝ)
    (hP : 0<P) (hb : 0<b) (hH : 0≤H) (hpos : 0<v x) (hPv : v x≤P)
    (hg : b≤‖gradient v x‖) (hHess : ‖rawHessian v x‖≤H) :
    ∀ i,|(actualTangentMatrix_isHermitian m v hv x).eigenvalues i|≤
      (m : ℝ)^2*(H/(b^2/P)) := by
  have hCoeff := (actual_normalized_coefficients_bound m v x P b H hP hb hH hpos hPv hg hHess).1
  exact hermitian_eigenvalue_abs_le_entries m (actualTangentMatrix_isHermitian m v hv x) _ (by positivity) hCoeff

theorem actual_curvature_abs_bound_of_C2_bounds (m : ℕ) (v : Ambient (m+1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (x : Ambient (m+1)) (P b H : ℝ)
    (hP : 0<P) (hb : 0<b) (hH : 0≤H) (hpos : 0<v x) (hPv : v x≤P)
    (hg : b≤‖gradient v x‖) (hHess : ‖rawHessian v x‖≤H) :
    |curvature v x|≤(m : ℝ)*(H/(b^2/P)) := by
  have hgn : gradient v x≠0 := norm_ne_zero_iff.mp (ne_of_gt (hb.trans_le hg))
  have hCoeff := (actual_normalized_coefficients_bound m v x P b H hP hb hH hpos hPv hg hHess).1
  have ht := actualTangentMatrix_trace m v hv x hpos hgn
  calc
    _=|(actualTangentMatrix m v x).trace| := by rw [ht,abs_neg]
    _≤∑ i : Fin m,|actualTangentMatrix m v x i i| := Finset.abs_sum_le_sum_abs _ _
    _≤∑ _i : Fin m,H/(b^2/P) := Finset.sum_le_sum (fun i _ => hCoeff i i)
    _=(m : ℝ)*(H/(b^2/P)) := by simp

theorem actualTangentMatrix_entries_le_hessian_ratio (m : ℕ) (v : Ambient (m+1) → ℝ)
    (x : Ambient (m+1)) (hpos : 0<v x) (hg : gradient v x≠0) :
    ∀ i j,|actualTangentMatrix m v x i j|≤‖rawHessian v x‖/energyWeight v x := by
  have h := (actual_normalized_coefficients_bound m v x (v x) ‖gradient v x‖ ‖rawHessian v x‖
    hpos (norm_pos_iff.mpr hg) (norm_nonneg _) hpos le_rfl le_rfl le_rfl).1
  simpa only [energyWeight,pointWeight] using h

theorem actual_eigenvalues_bound_of_hessian_ratio (m : ℕ) (v : Ambient (m+1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (x : Ambient (m+1)) (hpos : 0<v x) (hg : gradient v x≠0)
    (L : ℝ) (hL : 0≤L) (hRatio : ‖rawHessian v x‖/energyWeight v x≤L) :
    ∀ i,|(actualTangentMatrix_isHermitian m v hv x).eigenvalues i|≤(m : ℝ)^2*L := by
  exact hermitian_eigenvalue_abs_le_entries m (actualTangentMatrix_isHermitian m v hv x) L hL
    (fun i j => (actualTangentMatrix_entries_le_hessian_ratio m v x hpos hg i j).trans hRatio)

theorem actual_curvature_abs_bound_of_hessian_ratio (m : ℕ) (v : Ambient (m+1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (x : Ambient (m+1)) (hpos : 0<v x) (hg : gradient v x≠0)
    (L : ℝ) (hRatio : ‖rawHessian v x‖/energyWeight v x≤L) :
    |curvature v x|≤(m : ℝ)*L := by
  have ht := actualTangentMatrix_trace m v hv x hpos hg
  calc
    _=|(actualTangentMatrix m v x).trace| := by rw [ht,abs_neg]
    _≤∑ i : Fin m,|actualTangentMatrix m v x i i| := Finset.abs_sum_le_sum_abs _ _
    _≤∑ _i : Fin m,L := Finset.sum_le_sum (fun i _ =>
      (actualTangentMatrix_entries_le_hessian_ratio m v x hpos hg i i).trans hRatio)
    _=(m : ℝ)*L := by simp

end HarmonicMeasure.Contact

