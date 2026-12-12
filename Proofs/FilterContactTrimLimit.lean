module

public import ActualProfileTrim
public import FilterMinorantLimit

@[expose] public section


/-! Filter-generalization of the separately checked `ActualContactTrimLimit` proof.
The actual spatial minorant and profile-control proofs are reused unchanged;
all source data are required eventually, so the zero heat time is never inserted
as a smooth function. This helper is conditional and is not a main theorem. -/
noncomputable section
open Set Filter MeasureTheory
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace
namespace HarmonicMeasure.Contact

theorem filter_actual_minorant_numerator_upper_of_contact_trimming {α : Type*} (𝓕 : Filter α) (m : ℕ) (hm : 2≤m)
    (v : α → Ambient (m+1) → ℝ) (ψ : Ambient (m+1) → ℝ)
    (hData : ∀ᶠ n in 𝓕,ContDiff ℝ ∞ (v n) ∧ (∀ x,0<v n x) ∧
      (∀ x,0<hessianTrace (v n) x))
    (hψ : ContDiff ℝ 1 ψ) (hψCompact : HasCompactSupport ψ) (hψ0 : ∀ x,0≤ψ x)
    (U : ℝ) (hU : 0≤U) (hψU : ∀ x,|ψ x|≤U)
    {G B : ℝ → ℝ} (hG : Relaxation.IsWeight G) (hBm : Measurable B)
    (CB MG : ℝ) (hCB : 0≤CB) (hMG : 0≤MG) (hGM : ∀ z∈Icc (0 : ℝ) 2,G z≤MG)
    (hB : ∀ h,|B h|≤CB*(1+|h|))
    (hminor : ∀ h t,Relaxation.EndpointAdmissible m h t → B h≤Relaxation.endpoint m G h t)
    (P a b M H : ℝ) (hP : 0<P) (ha : 0<a) (hb : 0<b) (hM : 0≤M) (hH : 0≤H)
    (hbound : ∀ᶠ n in 𝓕,∀ x,v n x≤P)
    (hExterior : ∀ᶠ n in 𝓕,∀ x∈cutoffTransitionRegion (m+1) ψ,
      a≤v n x ∧ b≤‖gradient (v n) x‖ ∧ ‖gradient (v n) x‖≤M ∧ ‖rawHessian (v n) x‖≤H)
    (ℓ : α → ℝ) (hℓ : ∀ᶠ n in 𝓕,0<ℓ n) (hℓlim : Tendsto ℓ 𝓕 atTop)
    (κ : ℝ) (hZ : Tendsto (fun n => (∫ x,ψ x*energyWeight (v n) x)/ℓ n) 𝓕 (𝓝 κ))
    (hTrim : ∀ η : ℝ,0<η → ∃ L x₀ : ℝ,∃ A : α → Set (Ambient (m+1)),
      0≤L ∧ 0<x₀ ∧ x₀≤2 ∧ (∀ n,MeasurableSet (A n)) ∧
      (∀ᶠ n in 𝓕,∀ x∈A n,gradient (v n) x≠0 ∧ ‖rawHessian (v n) x‖/energyWeight (v n) x≤L ∧
        ∃ r : ℝ,r∈contactRadii (m+1) (v n) x ∧ r≤1 ∧ x₀≤r*‖gradient (v n) x‖/v n x) ∧
      ∀ᶠ n in 𝓕,(∫ x in (A n)ᶜ,ψ x*(energyWeight (v n) x+‖rawHessian (v n) x‖))/ℓ n≤η) :
    ∀ δ : ℝ,0<δ → ∀ᶠ n in 𝓕,
      (∫ x,(ψ x*energyWeight (v n) x)*B (curvature (v n) x))/ℓ n≤δ := by
  let N := fun n => ∫ x,(ψ x*energyWeight (v n) x)*B (curvature (v n) x)
  let Z := fun n => ∫ x,ψ x*energyWeight (v n) x
  let D := 2*CB+MG*3^m
  have hD : 0≤D := by dsimp [D];positivity
  let ι := {q : ℝ × (ℝ × (α → Set (Ambient (m+1)))) //
    0≤q.1 ∧ 0<q.2.1 ∧ q.2.1≤2 ∧ (∀ n,MeasurableSet (q.2.2 n)) ∧
    ∀ᶠ n in 𝓕,∀ x∈q.2.2 n,gradient (v n) x≠0 ∧ ‖rawHessian (v n) x‖/energyWeight (v n) x≤q.1 ∧
      ∃ r : ℝ,r∈contactRadii (m+1) (v n) x ∧ r≤1 ∧ q.2.1≤r*‖gradient (v n) x‖/v n x}
  let bad : ι → α → ℝ := fun i n => ∫ x in (i.1.2.2 n)ᶜ,
    (ψ x*energyWeight (v n) x)*(1+|curvature (v n) x|)
  have htrim : ∀ η : ℝ,0<η → ∃ i : ι,∀ᶠ n in 𝓕,bad i n/ℓ n≤η := by
    intro η hη
    let Q := (((m+1 : ℕ) : ℝ)+1)
    have hQ : 0<Q := by dsimp [Q];positivity
    obtain ⟨L,x₀,A,hL,hx,hx2,hA,hGood,hBad⟩ := hTrim (η/Q) (div_pos hη hQ)
    let i : ι := ⟨(L,(x₀,A)),hL,hx,hx2,hA,hGood⟩
    refine ⟨i,?_⟩
    filter_upwards [hBad,hData,hℓ] with n hn hDn hln
    have hb := actual_bad_profile_integral_le_hessianControl (m+1) (v n) ψ hDn.1 hDn.2.1 hψ.continuous hψCompact hψ0 (A n)
    have h1 : bad i n/ℓ n≤Q*((∫ x in (A n)ᶜ,ψ x*(energyWeight (v n) x+‖rawHessian (v n) x‖))/ℓ n) := by
      calc
        _≤(Q*(∫ x in (A n)ᶜ,ψ x*(energyWeight (v n) x+‖rawHessian (v n) x‖)))/ℓ n :=
          div_le_div_of_nonneg_right hb hln.le
        _=_ := by ring
    exact h1.trans ((mul_le_mul_of_nonneg_left hn hQ.le).trans_eq (by field_simp [hQ.ne']))
  have hbudget : ∀ i : ι,∀ γ : ℝ,0<γ → ∃ A₀ : ℝ,∀ᶠ n in 𝓕,
      N n≤A₀+γ*Z n+D*bad i n := by
    intro i γ hγ
    obtain ⟨ε,A₀,hε,hε1,hA₀,hAll⟩ := exists_actual_spatial_minorant_budget m hm ψ hψ hψCompact hψ0 U hU hψU
      hG hBm CB MG hCB hMG hGM hB hminor P a b M H i.1.1 i.1.2.1 γ
      hP ha hb hM hH i.2.1 i.2.2.1 i.2.2.2.1 hγ
    refine ⟨A₀,?_⟩
    filter_upwards [hExterior,i.2.2.2.2.2,hData,hbound] with n hEn hGoodn hDn hBn
    exact hAll (v n) hDn.1 hDn.2.1 hDn.2.2 hBn hEn
      (i.1.2.2 n) (i.2.2.2.2.1 n) hGoodn
  exact filter_minorant_numerator_upper_of_spatial_budgets 𝓕 N Z ℓ bad κ D hD hℓ hℓlim hZ htrim hbudget

end HarmonicMeasure.Contact
