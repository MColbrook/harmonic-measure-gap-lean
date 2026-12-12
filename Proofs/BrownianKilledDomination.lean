module

public import BrownianKilledPositive
public import BrownianSphereMaximum

@[expose] public section


/-! A coarse actual comparison between full and killed landing probabilities
inside an isolated surrounding ball. The constant is chosen before the
larger compact set and every Borel landing target. It is derived from
genuine annular Harnack and the proved positive killed-hit probability.
No desired cylinder estimate is assumed.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ENNReal NNReal Classical

namespace HarmonicMeasure.Heat

theorem exists_brownian_killed_domination_constant (d : ℕ) (hd : 3≤d)
    (K : Set (Ambient d)) (hK : IsCompact K)
    (hHalf : K⊆closedBall (0 : Ambient d) (1/2)) (hcap : newtonianCapacityOn d K≠0) :
    ∃ B : ℝ,1≤B ∧ ∀ (E : Set (Ambient d)) (hE : IsCompact E),
      K⊆E → E∩ball (0 : Ambient d) 2⊆K →
      ∀ (A : Set (Ambient d)), MeasurableSet A → A⊆K →
      ∀ x∈sphere (0 : Ambient d) 1,
        hittingProbability d (ball (0 : Ambient d) 2∩Kᶜ)
          (isOpen_ball.inter hK.isClosed.isOpen_compl) A x ≤
            hittingProbability d Eᶜ hE.isClosed.isOpen_compl A x ∧
        hittingProbability d Eᶜ hE.isClosed.isOpen_compl A x ≤
          B*hittingProbability d (ball (0 : Ambient d) 2∩Kᶜ)
            (isOpen_ball.inter hK.isClosed.isOpen_compl) A x := by
  let V := ball (0 : Ambient d) 2
  let D := V∩Kᶜ
  have hD : IsOpen D := isOpen_ball.inter hK.isClosed.isOpen_compl
  obtain ⟨η,hη,hη1,hηbound⟩ := exists_brownian_killed_unitSphere_lower d hd K hK hHalf hcap
  obtain ⟨C,hC,hCmp⟩ := exists_hittingProbability_unitSphere_comparison_constant d hd
  refine ⟨C/η,(one_le_div hη).mpr (hη1.trans hC),?_⟩
  intro E hE hKE hLocal A hA hAK x hx
  let U := Eᶜ
  have hU : IsOpen U := hE.isClosed.isOpen_compl
  have hsub : D⊆U := fun z hz hzE => hz.2 (hLocal ⟨hzE,hz.1⟩)
  have hKU : K⊆Uᶜ := fun z hz => by simpa only [U,mem_compl_iff,not_not] using hKE hz
  have hAnn : {z : Ambient d | (1/2 : ℝ)<‖z‖ ∧ ‖z‖<2}⊆D := by
    intro z hz
    exact ⟨mem_ball_zero_iff.mpr hz.2,fun h =>
      not_le_of_gt hz.1 (mem_closedBall_zero_iff.mp (hHalf h))⟩
  have hSphereD (z : Ambient d) (hz : z∈sphere (0 : Ambient d) 1) : z∈D := by
    apply hAnn
    change (1/2 : ℝ)<‖z‖ ∧ ‖z‖<2
    rw [mem_sphere_zero_iff_norm.mp hz]
    norm_num
  have hSphereU : sphere (0 : Ambient d) 1⊆U := fun z hz => hsub (hSphereD z hz)
  have hCont : ContinuousOn (hittingProbability d U hU A) (sphere (0 : Ambient d) 1) :=
    (hittingProbability_contDiffOn d hd U hU A hA).continuousOn.mono hSphereU
  have hne : (sphere (0 : Ambient d) 1).Nonempty := ⟨x,hx⟩
  obtain ⟨m,hm,hMax⟩ := (isCompact_sphere (0 : Ambient d) 1).exists_isMaxOn hne hCont
  let M := brownianExitLaw d U hU m A
  have hMt : M≠⊤ := measure_ne_top _ _
  have hMbound : ∀ z∈sphere (0 : Ambient d) 1,brownianExitLaw d U hU z A≤M := by
    intro z hz
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) hMt).mp
    exact hMax hz
  have hOuter : ∀ z∈frontier V,brownianExitLaw d U hU z A≤M := by
    intro z hz
    have hn : ‖z‖=2 := mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hz)
    apply brownianExitLaw_le_sphere_bound d U hU A hA 0 1
      (fun y hy => closedBall_subset_closedBall (by norm_num : (1/2 : ℝ)≤1) (hHalf (hAK hy)))
      M hMbound z
    intro hz1
    have hn1 := mem_closedBall_zero_iff.mp hz1
    linarith
  have hComp (z : Ambient d) (hz : z∈sphere (0 : Ambient d) 1) :=
    brownianExitLaw_killed_comparison d U V K hU isOpen_ball hK.isClosed hKU hsub z
      (hSphereD z hz) (brownian_exit_ae_finite_of_subset_ball d (by omega) D 0
        (by norm_num : (0 : ℝ)<2) inter_subset_left z) A hA hAK M hOuter
  have hMain := (hComp m hm).2
  have hbt : brownianExitLaw d D hD m Vᶜ≠⊤ := measure_ne_top _ _
  have hat : brownianExitLaw d D hD m A≠⊤ := measure_ne_top _ _
  have hR := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hat,ENNReal.mul_ne_top hMt hbt⟩) hMain
  rw [ENNReal.toReal_add hat (ENNReal.mul_ne_top hMt hbt),ENNReal.toReal_mul] at hR
  have hMass := brownian_killed_inner_outer_mass_le_one d V K isOpen_ball hK.isClosed
    (fun z hz => mem_ball_zero_iff.mpr (by have hn := mem_closedBall_zero_iff.mp (hHalf hz);linarith)) m
  have hKt : brownianExitLaw d D hD m K≠⊤ := measure_ne_top _ _
  have hMassR := ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞)≠⊤) hMass
  rw [ENNReal.toReal_add hKt hbt,ENNReal.toReal_one] at hMassR
  have hηm := hηbound m hm
  change η≤(brownianExitLaw d D hD m K).toReal at hηm
  have hηM : η*M.toReal≤(brownianExitLaw d D hD m A).toReal := by
    change M.toReal≤(brownianExitLaw d D hD m A).toReal+
      M.toReal*(brownianExitLaw d D hD m Vᶜ).toReal at hR
    nlinarith [ENNReal.toReal_nonneg (a := M)]
  have hHarnack := hCmp D hD hAnn A hA m hm x hx
  constructor
  · apply ENNReal.toReal_mono (measure_ne_top _ _) (hComp x hx).1
  · have hMx : hittingProbability d U hU A x≤M.toReal := hMax hx
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hη).mpr
    change (brownianExitLaw d D hD m A).toReal≤C*hittingProbability d D hD A x at hHarnack
    nlinarith

end HarmonicMeasure.Heat
