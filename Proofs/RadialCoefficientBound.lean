module

public import ActualRadialIntegrability

@[expose] public section


/-! A uniform bound for the literal radial formula on a compact box of
matrix, mixed, normal and weight coefficients, with z bounded away from 0.
All coefficient bounds are pointwise numerical bounds, not desired integral
constraints. Compactness supplies the unspecified source O(1) constant. -/
noncomputable section
open Set Filter MeasureTheory Matrix
open HarmonicMeasure.Reduction
open scoped Topology BigOperators
namespace HarmonicMeasure.Contact

abbrev RadialCoefficientData (m : ℕ) :=
  (Fin m → Fin m → ℝ) × ((Fin m → ℝ) × (ℝ × (ℝ × ℝ)))

def coefficientRadialProfile (m : ℕ) (p : RadialCoefficientData m × ℝ) : ℝ :=
  radialIntegrand (Matrix.det (1-p.2 • Matrix.of p.1.1))
    (mixedJacobian (Matrix.of p.1.1) p.1.2.1 p.1.2.2.1 p.2)
    p.1.2.2.2.1 p.1.2.2.2.2 p.2

theorem coefficientRadialProfile_continuousOn (m : ℕ) :
    ContinuousOn (coefficientRadialProfile m) {p | p.2≠0} := by
  have hT : Continuous (fun p : RadialCoefficientData m × ℝ => (Matrix.of p.1.1 : Matrix (Fin m) (Fin m) ℝ)) :=
    continuous_fst.fst
  have hA : Continuous (fun p : RadialCoefficientData m × ℝ => (1 : Matrix (Fin m) (Fin m) ℝ)-p.2 • Matrix.of p.1.1) :=
    continuous_const.sub (continuous_snd.smul hT)
  have hJ := hA.matrix_det
  have hC := (cofactorQuadratic_joint_continuous m).comp (hA.prodMk continuous_fst.snd.fst)
  have hM : Continuous (fun p : RadialCoefficientData m × ℝ =>
      mixedJacobian (Matrix.of p.1.1) p.1.2.1 p.1.2.2.1 p.2) :=
    (continuous_fst.snd.snd.fst.mul hJ).add (continuous_snd.mul hC)
  have hz : ∀ p : RadialCoefficientData m × ℝ, p∈{p | p.2≠0} → p.2≠0 := by intro p hp;exact hp
  unfold coefficientRadialProfile radialIntegrand
  exact (((hJ.neg.mul continuous_fst.snd.snd.snd.fst).continuousOn.div
      (continuous_snd.pow 2).continuousOn (fun p hp => pow_ne_zero 2 (hz p hp))).add
    ((hM.mul continuous_fst.snd.snd.snd.fst).continuousOn.div continuous_snd.continuousOn hz)).add
      (continuous_fst.snd.snd.snd.snd.continuousOn.mul
        (((hJ.continuousOn.div continuous_snd.continuousOn hz).add hM.continuousOn).sub hJ.continuousOn))

theorem radialIntegrand_uniform_coefficient_bound (m : ℕ) (B ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ, 0≤C ∧ ∀ (T : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) (h L D z : ℝ),
      (∀ i j, |T i j|≤B) → (∀ i, |u i|≤B) → |h|≤B → |L|≤B → |D|≤B →
      z∈Icc ε 2 → |radialIntegrand (Matrix.det (1-z • T)) (mixedJacobian T u h z) L D z|≤C := by
  let K : Set (RadialCoefficientData m × ℝ) :=
    (Icc (fun _ _ => -B) (fun _ _ => B) ×ˢ
      (Icc (fun _ => -B) (fun _ => B) ×ˢ (Icc (-B) B ×ˢ (Icc (-B) B ×ˢ Icc (-B) B)))) ×ˢ Icc ε 2
  have hK : IsCompact K :=
    (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))).prod isCompact_Icc
  have hc : ContinuousOn (coefficientRadialProfile m) K :=
    (coefficientRadialProfile_continuousOn m).mono (by intro p hp;exact (hε.trans_le hp.2.1).ne')
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro T u h L D z hT hu hh hL hD hz
  have hmem : (((T, (u,(h,(L,D)))),z) : RadialCoefficientData m × ℝ)∈K := by
    refine ⟨⟨?_,⟨?_,⟨abs_le.mp hh,⟨abs_le.mp hL,abs_le.mp hD⟩⟩⟩⟩,hz⟩
    · exact ⟨fun i j => (abs_le.mp (hT i j)).1,fun i j => (abs_le.mp (hT i j)).2⟩
    · exact ⟨fun i => (abs_le.mp (hu i)).1,fun i => (abs_le.mp (hu i)).2⟩
  exact (hC _ hmem).trans (le_max_left _ _)

end HarmonicMeasure.Contact
