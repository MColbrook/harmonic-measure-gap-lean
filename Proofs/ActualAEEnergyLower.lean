module

public import ActualAELogFatou
public import ActualLocalizedWLower
public import ActualLocalizedHnnLower

@[expose] public section


/-! Full-mass almost-everywhere energy bounds. The two bounded integration-by-
parts remainders are reused from the checked localized proofs; the source test
has integral exactly the source mass because it is one near almost every source
point. No limiting energy inequality is an input. -/
noncomputable section
open Filter MeasureTheory Set Real
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Contact
open scoped Topology ENNReal InnerProductSpace ContDiff
namespace HarmonicMeasure.Heat

theorem actual_W_lower_ae (d : ℕ) (hd : 3≤d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ=0)
    (hmass : 0<μ univ) (hU : ∀ x,newtonianPotential d μ x≤1)
    {g₀ : Ambient d → Ambient d} (hg₀ : MemLp g₀ 2 volume)
    (hw : BMCompactPDE.HasWeakGradientOn univ (fun x => (newtonianPotential d μ x).toReal) g₀)
    (hsource : ∀ φ : Ambient d → ℝ,ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ x,φ x ∂μ)=∫ x,inner ℝ (g₀ x) (gradient φ x))
    {s : ℝ}
    (hs : (d : ℝ)-1<s) (hsd : s<(d : ℝ))
    (ψ : Ambient d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hψn : ∀ x,0≤ψ x)
    (hGood : ∀ᵐ y ∂μ,newtonianPotential d μ y=1 ∧ (∀ᶠ x in 𝓝 y,ψ x=1) ∧
      ∃ C r₀ : ℝ,0≤C ∧ 0<r₀ ∧ ∀ r : ℝ,0<r → r<r₀ → μ (Metric.ball y r)≤ENNReal.ofReal (C*r^s)) :
    ∀ ε : ℝ,0<ε → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      (s-(d : ℝ)+2)*(μ univ).toReal-ε≤
        (∫ x,ψ x*energyWeight (vacancy d μ (ρ^2)) x)/logScale ρ := by
  have hfatou := actual_vacancy_log_fatou_ae d hd μ K hK hμ hmass hU hs hsd ψ hψ hcψ hψn hGood
  apply transfer_logScale_lower_of_bounded_error
    (fun ρ => ∫ x,ψ x*energyWeight (vacancy d μ (ρ^2)) x)
    (fun ρ => ∫ x,ψ x*density d μ (ρ^2) x*(-Real.log (vacancy d μ (ρ^2) x)))
    ((s-(d : ℝ)+2)*(μ univ).toReal) (∫ x,|hessianTrace ψ x|) ?_ hfatou
  intro ρ hρ
  have hv := vacancy_contDiff d hd μ K hK hμ (sq_pos_of_pos hρ)
  have hvbounds := fun x => vacancy_pos_le_one d hd μ K hK hμ hmass hU (sq_pos_of_pos hρ) x
  have hR := entropy_energy_uniform_remainder d (vacancy d μ (ρ^2)) ψ hv
    (fun x => (hvbounds x).1) (fun x => (hvbounds x).2) hψ hcψ
  have htrace : hessianTrace (vacancy d μ (ρ^2))=density d μ (ρ^2) :=
    funext (hessianTrace_vacancy_eq_density d hd μ K hK hμ hU hg₀ hw hsource (sq_pos_of_pos hρ))
  rw [htrace] at hR
  have hneg : (∫ x,ψ x*density d μ (ρ^2) x*(-Real.log (vacancy d μ (ρ^2) x)))=
      -(∫ x,ψ x*(density d μ (ρ^2) x*Real.log (vacancy d μ (ρ^2) x))) := by
    rw [←integral_neg]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by ring
  rw [hneg,sub_neg_eq_add]
  exact hR


theorem actual_Hnn_lower_ae (d : ℕ) (hd : 3≤d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ=0)
    (hmass : 0<μ univ) (hU : ∀ x,newtonianPotential d μ x≤1)
    {g₀ : Ambient d → Ambient d} (hg₀ : MemLp g₀ 2 volume)
    (hw : BMCompactPDE.HasWeakGradientOn univ (fun x => (newtonianPotential d μ x).toReal) g₀)
    (hsource : ∀ φ : Ambient d → ℝ,ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ x,φ x ∂μ)=∫ x,inner ℝ (g₀ x) (gradient φ x))
    {s : ℝ}
    (hs : (d : ℝ)-1<s) (hsd : s<(d : ℝ))
    (ψ : Ambient d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hψn : ∀ x,0≤ψ x) (hψle : ∀ x,ψ x≤1)
    (hGood : ∀ᵐ y ∂μ,newtonianPotential d μ y=1 ∧ (∀ᶠ x in 𝓝 y,ψ x=1) ∧
      ∃ C r₀ : ℝ,0≤C ∧ 0<r₀ ∧ ∀ r : ℝ,0<r → r<r₀ → μ (Metric.ball y r)≤ENNReal.ofReal (C*r^s)) :
    ∀ ε : ℝ,0<ε → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      (s-(d : ℝ)+1)*(μ univ).toReal-ε≤
        (∫ x,ψ x*normalSecond (rawHessian (vacancy d μ (ρ^2)) x) (gradient (vacancy d μ (ρ^2)) x))/logScale ρ := by
  let Cg : ℝ := 2*(2 : ℝ)^((d : ℝ)/2)
  let N : ℝ → ℝ := fun ρ => -(∫ x,ψ x*(Real.log ‖gradient (vacancy d μ (ρ^2)) x‖*density d μ (ρ^2) x))
  let mψ : ℝ := ∫ x,ψ x ∂μ
  have hShift := actual_shifted_gradient_log_fatou_ae d hd μ K hK hμ hmass hU hg₀ hw hsource
    hs hsd ψ hψ hcψ hψn hGood
  have hM : Tendsto (fun ρ : ℝ => (Real.log (Cg/ρ)/logScale ρ)*(∫ x,ψ x*density d μ (ρ^2) x))
      (𝓝[>] (0 : ℝ)) (𝓝 mψ) := by
    have h := (log_div_scale_tendsto_one (by dsimp [Cg];positivity : 0<Cg)).mul
      (actual_heat_test_mass_tendsto d μ K hK hμ ψ hψ.continuous hcψ hψn hψle)
    simpa only [one_mul] using h
  have hN : ∀ ε : ℝ,0<ε → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      ((s-(d : ℝ)+2)*(μ univ).toReal-mψ)-ε≤N ρ/logScale ρ := by
    intro ε hε
    have he := hM.eventually (gt_mem_nhds (show mψ<mψ+ε/2 by linarith))
    filter_upwards [hShift (ε/2) (by linarith),he] with ρ hsh heρ
    have hEq : N ρ/logScale ρ=
        (Real.log (Cg/ρ)*(∫ x,ψ x*density d μ (ρ^2) x)-
          (∫ x,ψ x*(Real.log ‖gradient (vacancy d μ (ρ^2)) x‖*density d μ (ρ^2) x)))/logScale ρ-
            (Real.log (Cg/ρ)/logScale ρ)*(∫ x,ψ x*density d μ (ρ^2) x) := by
      dsimp [N]
      ring
    rw [hEq]
    linarith
  obtain ⟨B,hB0,hB⟩ := exists_cutoff_gradient_bound d ψ hψ hcψ
  let Cψ : ℝ := (∫ x,‖gradient ψ x‖)+B*(∫ x,‖g₀ x‖^2)
  have hError : ∀ ρ : ℝ,0<ρ →
      |(∫ x,ψ x*normalSecond (rawHessian (vacancy d μ (ρ^2)) x) (gradient (vacancy d μ (ρ^2)) x))-N ρ|≤Cψ := by
    intro ρ hρ
    have hv := vacancy_contDiff d hd μ K hK hμ (sq_pos_of_pos hρ)
    have ht : hessianTrace (vacancy d μ (ρ^2))=density d μ (ρ^2) :=
      funext (hessianTrace_vacancy_eq_density d hd μ K hK hμ hU hg₀ hw hsource (sq_pos_of_pos hρ))
    have htrace : ∀ x,0<hessianTrace (vacancy d μ (ρ^2)) x := by
      rw [ht]
      exact density_pos d μ K hK hμ hmass (sq_pos_of_pos hρ)
    have hm := memLp_gradient_vacancy d hd μ K hK hμ hU hg₀ hw (sq_pos_of_pos hρ)
    have hgi : Integrable (fun x => ‖gradient (vacancy d μ (ρ^2)) x‖^2) :=
      (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
    have hR := weighted_log_gradient_energy_remainder d (vacancy d μ (ρ^2)) ψ hv htrace hψ hcψ hψn B hB0 hB hgi
    rw [ht] at hR
    have hE := integral_sq_gradient_vacancy_le d hd μ K hK hμ hU hg₀ hw (sq_pos_of_pos hρ)
    change |(∫ x,ψ x*normalSecond (rawHessian (vacancy d μ (ρ^2)) x) (gradient (vacancy d μ (ρ^2)) x))-
      (-(∫ x,ψ x*(Real.log ‖gradient (vacancy d μ (ρ^2)) x‖*density d μ (ρ^2) x)))|≤_
    rw [sub_neg_eq_add]
    apply hR.trans
    change (∫ x,‖gradient ψ x‖)+B*(∫ x,‖gradient (vacancy d μ (ρ^2)) x‖^2)≤
      (∫ x,‖gradient ψ x‖)+B*(∫ x,‖g₀ x‖^2)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hE hB0)
  have hLower := transfer_logScale_lower_of_bounded_error
    (fun ρ => ∫ x,ψ x*normalSecond (rawHessian (vacancy d μ (ρ^2)) x) (gradient (vacancy d μ (ρ^2)) x))
    N ((s-(d : ℝ)+2)*(μ univ).toReal-mψ) Cψ hError hN
  have hψAE : ψ=ᵐ[μ] (fun _ => (1 : ℝ)) := hGood.mono fun y hy => by
    have hNear : ∀ᶠ x in 𝓝 y,ψ x=1 := hy.2.1
    exact hNear.self_of_nhds
  have hmassψ : mψ=(μ univ).toReal := by
    change (∫ x,ψ x ∂μ)=_
    rw [integral_congr_ae hψAE]
    simp only [integral_const,smul_eq_mul,measureReal_def,mul_one]
  intro ε hε
  filter_upwards [hLower ε hε] with ρ hρ
  rw [hmassψ] at hρ
  apply le_trans ?_ hρ
  nlinarith

end HarmonicMeasure.Heat
