module

public import CoordinateOperatorBound

@[expose] public section


/-! Continuous linear reconstruction of the actual first and second
Frechet derivatives from their finite coordinate jets. -/
noncomputable section
open Filter Set PDE
open scoped Topology
namespace HarmonicMeasure.Annular

def zeroJetSlot (d : ℕ) : SecondJetIndex d := ⟨⟨0,by decide⟩,Fin.elim0⟩
def firstJetSlot (d : ℕ) (i : Fin d) : SecondJetIndex d := ⟨⟨1,by decide⟩,fun _ => i⟩
def secondJetSlot (d : ℕ) (i j : Fin d) : SecondJetIndex d :=
  ⟨⟨2,by decide⟩,Fin.cases i (fun _ => j)⟩

def jetFirstDerivative (d : ℕ) : (SecondJetIndex d → ℝ) →L[ℝ] (Vec d →L[ℝ] ℝ) :=
  ∑ i : Fin d,(ContinuousLinearMap.proj (firstJetSlot d i)).smulRight (ContinuousLinearMap.proj i)

def jetSecondDerivative (d : ℕ) :
    (SecondJetIndex d → ℝ) →L[ℝ] (Vec d →L[ℝ] (Vec d →L[ℝ] ℝ)) := by
  letI : NormedAddCommGroup (Vec d →L[ℝ] (Vec d →L[ℝ] ℝ)) := inferInstance
  letI : NormedSpace ℝ (Vec d →L[ℝ] (Vec d →L[ℝ] ℝ)) := inferInstance
  exact ∑ i : Fin d,∑ j : Fin d,(ContinuousLinearMap.proj (secondJetSlot d i j)).smulRight
    ((ContinuousLinearMap.proj i).smulRight (ContinuousLinearMap.proj j))

theorem native_basis_sum (d : ℕ) (v : Vec d) : (∑ i : Fin d,v i • basisVec i)=v := by
  classical
  ext j
  simp [basisVec,Pi.single_apply,mul_ite]

theorem jetFirstDerivative_apply (d : ℕ) (a : SecondJetIndex d → ℝ) (v : Vec d) :
    jetFirstDerivative d a v=∑ i : Fin d,a (firstJetSlot d i)*v i := by
  simp [jetFirstDerivative]

theorem jetSecondDerivative_apply (d : ℕ) (a : SecondJetIndex d → ℝ) (v w : Vec d) :
    jetSecondDerivative d a v w=∑ i : Fin d,∑ j : Fin d,a (secondJetSlot d i j)*(v i*w j) := by
  simp [jetSecondDerivative,mul_assoc]

theorem zeroJetSlot_value {d : ℕ} (v : Vec d → ℝ) (x : Vec d) :
    coordinateSecondJet v x (zeroJetSlot d)=v x := rfl

theorem first_derivative_eq_coordinate_jet {d : ℕ} (v : Vec d → ℝ) (x : Vec d) :
    fderiv ℝ v x=jetFirstDerivative d (coordinateSecondJet v x) := by
  ext z
  calc
    fderiv ℝ v x z=fderiv ℝ v x (∑ i : Fin d,z i • basisVec i) := by rw [native_basis_sum]
    _=∑ i : Fin d,z i*euclideanCoordDeriv i v x := by simp [euclideanCoordDeriv]
    _=jetFirstDerivative d (coordinateSecondJet v x) z := by
      rw [jetFirstDerivative_apply]
      apply Finset.sum_congr rfl
      intro i _
      simp only [coordinateSecondJet,firstJetSlot,iteratedCoordDeriv]
      rw [mul_comm]

theorem second_derivative_eq_coordinate_jet {d : ℕ} (v : Vec d → ℝ) (x : Vec d)
    (hv : ContDiffAt ℝ 2 v x) :
    fderiv ℝ (fderiv ℝ v) x=jetSecondDerivative d (coordinateSecondJet v x) := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ v) x := by
    have hc : ContDiffAt ℝ 1 (fderiv ℝ v) x := hv.fderiv_right (by norm_num)
    exact hc.differentiableAt (by norm_num)
  have he (i j : Fin d) : coordinateSecondJet v x (secondJetSlot d i j)=
      (fderiv ℝ (fderiv ℝ v) x (basisVec i)) (basisVec j) := by
    change euclideanCoordSecondDeriv j i v x=_
    unfold euclideanCoordSecondDeriv euclideanCoordDeriv
    rw [fderiv_clm_apply]
    · simp
    · exact hfd
    · exact differentiableAt_const _
  ext z w
  calc
    (fderiv ℝ (fderiv ℝ v) x z) w=
        (fderiv ℝ (fderiv ℝ v) x (∑ i : Fin d,z i • basisVec i))
          (∑ j : Fin d,w j • basisVec j) := by simp only [native_basis_sum]
    _=∑ i : Fin d,∑ j : Fin d,(z i*w j)*
        (fderiv ℝ (fderiv ℝ v) x (basisVec i)) (basisVec j) := by
      simp [Finset.mul_sum,mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _=jetSecondDerivative d (coordinateSecondJet v x) z w := by
      rw [jetSecondDerivative_apply]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [he]
      ring

end HarmonicMeasure.Annular
