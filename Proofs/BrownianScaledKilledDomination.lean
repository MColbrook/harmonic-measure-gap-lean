module

public import BrownianKilledDomination
public import BrownianScaledHarnack

@[expose] public section


/-! Scale-uniform full/killed comparison derived from an actual uniform
killed-hit lower bound. This is the general stopping lemma; the next
homothetic consumer supplies that lower bound from actual capacity, rather
than assuming the desired cylinder conclusion.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ENNReal NNReal Classical

namespace HarmonicMeasure.Heat

theorem exists_brownian_scaled_killed_domination_constant (d : ℕ) (hd : 3≤d)
    (η : ℝ) (hη : 0<η) (hη1 : η≤1) :
    ∃ B : ℝ,1≤B ∧ ∀ (c : Ambient d) (r : ℝ),0<r →
      ∀ (K : Set (Ambient d)) (hK : IsCompact K),K⊆closedBall c (r/2) →
      (∀ y∈sphere c r,η≤hittingProbability d (ball c (2*r)∩Kᶜ)
        (isOpen_ball.inter hK.isClosed.isOpen_compl) K y) →
      ∀ (E : Set (Ambient d)) (hE : IsCompact E),
      K⊆E → E∩ball c (2*r)⊆K →
      ∀ (A : Set (Ambient d)), MeasurableSet A → A⊆K →
      ∀ x∈sphere c r,
        hittingProbability d (ball c (2*r)∩Kᶜ) (isOpen_ball.inter hK.isClosed.isOpen_compl) A x ≤
          hittingProbability d Eᶜ hE.isClosed.isOpen_compl A x ∧
        hittingProbability d Eᶜ hE.isClosed.isOpen_compl A x ≤
          B*hittingProbability d (ball c (2*r)∩Kᶜ) (isOpen_ball.inter hK.isClosed.isOpen_compl) A x := by
  obtain ⟨C,hC,hCmp⟩ := exists_hittingProbability_scaledSphere_comparison_constant d hd
  refine ⟨C/η,(one_le_div hη).mpr (hη1.trans hC),?_⟩
  intro c r hr K hK hHalf hηbound E hE hKE hLocal A hA hAK x hx
  let V := ball c (2*r)
  let D := V∩Kᶜ
  let U := Eᶜ
  have hD : IsOpen D := isOpen_ball.inter hK.isClosed.isOpen_compl
  have hU : IsOpen U := hE.isClosed.isOpen_compl
  have hsub : D⊆U := fun z hz hzE => hz.2 (hLocal ⟨hzE,hz.1⟩)
  have hKU : K⊆Uᶜ := fun z hz => by simpa only [U,mem_compl_iff,not_not] using hKE hz
  have hAnn : {z : Ambient d | r/2<dist z c ∧ dist z c<2*r}⊆D := by
    intro z hz
    exact ⟨mem_ball.mpr hz.2,fun h => not_le_of_gt hz.1 (mem_closedBall.mp (hHalf h))⟩
  have hSphereD (z : Ambient d) (hz : z∈sphere c r) : z∈D := by
    apply hAnn
    change r/2<dist z c ∧ dist z c<2*r
    rw [mem_sphere.mp hz]
    constructor <;> linarith
  have hSphereU : sphere c r⊆U := fun z hz => hsub (hSphereD z hz)
  have hCont : ContinuousOn (hittingProbability d U hU A) (sphere c r) :=
    (hittingProbability_contDiffOn d hd U hU A hA).continuousOn.mono hSphereU
  obtain ⟨m,hm,hMax⟩ := (isCompact_sphere c r).exists_isMaxOn ⟨x,hx⟩ hCont
  let M := brownianExitLaw d U hU m A
  have hMt : M≠⊤ := measure_ne_top _ _
  have hMbound : ∀ z∈sphere c r,brownianExitLaw d U hU z A≤M := by
    intro z hz
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) hMt).mp
    exact hMax hz
  have hOuter : ∀ z∈frontier V,brownianExitLaw d U hU z A≤M := by
    intro z hz
    have hn : dist z c=2*r := mem_sphere.mp (frontier_ball_subset_sphere hz)
    apply brownianExitLaw_le_sphere_bound d U hU A hA c r
      (fun y hy => closedBall_subset_closedBall (by linarith : r/2≤r) (hHalf (hAK hy))) M hMbound z
    intro hz1
    have hn1 := mem_closedBall.mp hz1
    rw [hn] at hn1
    linarith
  have hComp (z : Ambient d) (hz : z∈sphere c r) :=
    brownianExitLaw_killed_comparison d U V K hU isOpen_ball hK.isClosed hKU hsub z
      (hSphereD z hz) (brownian_exit_ae_finite_of_subset_ball d (by omega) D c
        (by positivity : 0<2*r) inter_subset_left z) A hA hAK M hOuter
  have hMain := (hComp m hm).2
  have hbt : brownianExitLaw d D hD m Vᶜ≠⊤ := measure_ne_top _ _
  have hat : brownianExitLaw d D hD m A≠⊤ := measure_ne_top _ _
  have hR := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hat,ENNReal.mul_ne_top hMt hbt⟩) hMain
  rw [ENNReal.toReal_add hat (ENNReal.mul_ne_top hMt hbt),ENNReal.toReal_mul] at hR
  have hMass := brownian_killed_inner_outer_mass_le_one d V K isOpen_ball hK.isClosed
    (fun z hz => mem_ball.mpr (by have hn := mem_closedBall.mp (hHalf hz);linarith)) m
  have hKt : brownianExitLaw d D hD m K≠⊤ := measure_ne_top _ _
  have hMassR := ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞)≠⊤) hMass
  rw [ENNReal.toReal_add hKt hbt,ENNReal.toReal_one] at hMassR
  have hηm := hηbound m hm
  change η≤(brownianExitLaw d D hD m K).toReal at hηm
  have hηM : η*M.toReal≤(brownianExitLaw d D hD m A).toReal := by
    change M.toReal≤(brownianExitLaw d D hD m A).toReal+
      M.toReal*(brownianExitLaw d D hD m Vᶜ).toReal at hR
    nlinarith [ENNReal.toReal_nonneg (a := M)]
  have hHarnack := hCmp c r hr D hD hAnn A hA m hm x hx
  constructor
  · apply ENNReal.toReal_mono (measure_ne_top _ _) (hComp x hx).1
  · have hMx : hittingProbability d U hU A x≤M.toReal := hMax hx
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hη).mpr
    change (brownianExitLaw d D hD m A).toReal≤C*hittingProbability d D hD A x at hHarnack
    nlinarith

end HarmonicMeasure.Heat
