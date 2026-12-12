module

public import HarmonicMeasure.AxialCutoff

@[expose] public section


/-! The source's actual continuation G(z)=2G(2)/z above two, with its
literal cutoff. The resulting Gamma is nonnegative, bounded, nondecreasing,
and Lipschitz on the full nonnegative axis, not only below two. -/
noncomputable section
open Set Filter MeasureTheory
namespace HarmonicMeasure.Contact

def continuedRadialWeight (G : ℝ → ℝ) (z : ℝ) : ℝ :=
  if 2<z then 2*G 2/z else G z

def fullCutoffWeight (G : ℝ → ℝ) (ε z : ℝ) : ℝ :=
  continuedRadialWeight G z*Relaxation.cutoff ε z

def fullCutoffGamma (G : ℝ → ℝ) (ε z : ℝ) : ℝ := z*fullCutoffWeight G ε z

theorem fullCutoffGamma_eq_min (G : ℝ → ℝ) (ε z : ℝ) :
    fullCutoffGamma G ε z = (min z 2*G (min z 2))*Relaxation.cutoff ε z := by
  by_cases hz : 2<z
  · simp only [fullCutoffGamma,fullCutoffWeight,continuedRadialWeight,if_pos hz,min_eq_right hz.le]
    field_simp [ne_of_gt (show 0<z by linarith)]
    <;> ring
  · simp only [fullCutoffGamma,fullCutoffWeight,continuedRadialWeight,if_neg hz,
      min_eq_left (le_of_not_gt hz)]
    ring

theorem exists_weight_lipschitz_bound {G : ℝ → ℝ} (hG : Relaxation.IsWeight G) :
    ∃ K M : ℝ, 0≤K ∧ 0≤M ∧
      (∀ z ∈ Icc (0 : ℝ) 2, |G z|≤M) ∧
      ∀ x ∈ Icc (0 : ℝ) 2, ∀ y ∈ Icc (0 : ℝ) 2, |G x-G y|≤K*|x-y| := by
  obtain ⟨K,hK⟩ := hG.lipschitz
  have hLip : ∀ x ∈ Icc (0 : ℝ) 2, ∀ y ∈ Icc (0 : ℝ) 2, |G x-G y|≤(K:ℝ)*|x-y| := by
    simpa only [Real.dist_eq] using (lipschitzOnWith_iff_dist_le_mul.mp hK)
  refine ⟨K,|G 0|+2*K,K.coe_nonneg,by positivity,?_,hLip⟩
  intro z hz
  have h := hLip z hz 0 (by norm_num)
  rw [sub_zero,abs_of_nonneg hz.1] at h
  rw [abs_of_nonneg (hG.nonnegative z hz)]
  have hKz := mul_le_mul_of_nonneg_left hz.2 K.coe_nonneg
  linarith [le_abs_self (G 0),le_abs_self (G z-G 0)]

theorem gamma_min_lipschitz {G : ℝ → ℝ} (hG : Relaxation.IsWeight G)
    (K M : ℝ) (hK : 0≤K) (hM : 0≤M)
    (hbound : ∀ z ∈ Icc (0 : ℝ) 2, |G z|≤M)
    (hLip : ∀ x ∈ Icc (0 : ℝ) 2, ∀ y ∈ Icc (0 : ℝ) 2, |G x-G y|≤K*|x-y|) :
    ∀ x ∈ Ici (0 : ℝ), ∀ y ∈ Ici (0 : ℝ),
      |min x 2*G (min x 2)-min y 2*G (min y 2)|≤(2*K+M)*|x-y| := by
  intro x hx y hy
  have hxm : min x 2 ∈ Icc (0 : ℝ) 2 := ⟨le_min hx (by norm_num),min_le_right _ _⟩
  have hym : min y 2 ∈ Icc (0 : ℝ) 2 := ⟨le_min hy (by norm_num),min_le_right _ _⟩
  have hmin : |min x 2-min y 2|≤|x-y| := by
    have hi : LipschitzWith 1 (fun z : ℝ => z) := LipschitzWith.id
    have hc : LipschitzWith 0 (fun _ : ℝ => (2 : ℝ)) :=
      LipschitzWith.of_dist_le_mul (by intro a b; simp)
    have hh := (hi.min hc).dist_le_mul x y
    simpa [Real.dist_eq] using hh
  have hprod : |min x 2*G (min x 2)-min y 2*G (min y 2)|≤
      (2*K+M)*|min x 2-min y 2| := by
    calc
      _ = |min x 2*(G (min x 2)-G (min y 2))+(min x 2-min y 2)*G (min y 2)| := by congr 1;ring
      _ ≤ |min x 2*(G (min x 2)-G (min y 2))|+|(min x 2-min y 2)*G (min y 2)| := abs_add_le _ _
      _ = min x 2*|G (min x 2)-G (min y 2)|+|min x 2-min y 2| *|G (min y 2)| := by
        rw [abs_mul,abs_mul,abs_of_nonneg hxm.1]
      _ ≤ 2*(K*|min x 2-min y 2|)+|min x 2-min y 2| *M :=
        add_le_add (mul_le_mul hxm.2 (hLip _ hxm _ hym) (abs_nonneg _) (by norm_num))
          (mul_le_mul_of_nonneg_left (hbound _ hym) (abs_nonneg _))
      _ = _ := by ring
  exact hprod.trans (mul_le_mul_of_nonneg_left hmin (by positivity))

theorem fullCutoffGamma_properties {G : ℝ → ℝ} (hG : Relaxation.IsWeight G)
    {ε : ℝ} (hε : 0<ε) :
    MonotoneOn (fullCutoffGamma G ε) (Ici (0 : ℝ)) ∧
      (∀ z ∈ Ici (0 : ℝ), 0≤fullCutoffGamma G ε z ∧ fullCutoffGamma G ε z≤2*G 2) ∧
      ∃ K : ℝ, 0≤K ∧ ∀ x ∈ Ici (0 : ℝ), ∀ y ∈ Ici (0 : ℝ),
        |fullCutoffGamma G ε x-fullCutoffGamma G ε y|≤K*|x-y| := by
  have hG2 : 0≤G 2 := hG.nonnegative 2 (by norm_num)
  have hmin (z : ℝ) (hz : 0≤z) : min z 2 ∈ Icc (0 : ℝ) 2 :=
    ⟨le_min hz (by norm_num),min_le_right _ _⟩
  have hgm (z : ℝ) (hz : 0≤z) : 0≤min z 2*G (min z 2) :=
    mul_nonneg (hmin z hz).1 (hG.nonnegative _ (hmin z hz))
  have hgb (z : ℝ) (hz : 0≤z) : min z 2*G (min z 2)≤2*G 2 :=
    hG.gamma_monotone (hmin z hz) (by norm_num) (min_le_right _ _)
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy hxy
    rw [fullCutoffGamma_eq_min,fullCutoffGamma_eq_min]
    exact mul_le_mul (hG.gamma_monotone (hmin x hx) (hmin y hy) (min_le_min hxy le_rfl))
      (Relaxation.cutoff_monotone hε hxy) (Relaxation.cutoff_nonnegative ε x) (hgm y hy)
  · intro z hz
    rw [fullCutoffGamma_eq_min]
    constructor
    · exact mul_nonneg (hgm z hz) (Relaxation.cutoff_nonnegative ε z)
    · calc
        _ ≤ min z 2*G (min z 2) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (Relaxation.cutoff_le_one ε z) (hgm z hz)
        _ ≤ 2*G 2 := hgb z hz
  · obtain ⟨K,M,hK,hM,hbound,hLip⟩ := exists_weight_lipschitz_bound hG
    obtain ⟨N,hN⟩ := cutoff_lipschitz ε
    refine ⟨(2*K+M)+(2*G 2)*N,by positivity,?_⟩
    intro x hx y hy
    rw [fullCutoffGamma_eq_min,fullCutoffGamma_eq_min]
    have hχ : |Relaxation.cutoff ε x-Relaxation.cutoff ε y|≤(N:ℝ)*|x-y| := by
      simpa only [Real.dist_eq] using hN.dist_le_mul x y
    have hγ := gamma_min_lipschitz hG K M hK hM hbound hLip x hx y hy
    have heq : (min x 2*G (min x 2))*Relaxation.cutoff ε x-
        (min y 2*G (min y 2))*Relaxation.cutoff ε y =
        (min x 2*G (min x 2)-min y 2*G (min y 2))*Relaxation.cutoff ε x+
        (min y 2*G (min y 2))*(Relaxation.cutoff ε x-Relaxation.cutoff ε y) := by ring
    rw [heq]
    calc
      _ ≤ |(min x 2*G (min x 2)-min y 2*G (min y 2))*Relaxation.cutoff ε x|+
          |(min y 2*G (min y 2))*(Relaxation.cutoff ε x-Relaxation.cutoff ε y)| := abs_add_le _ _
      _ = |min x 2*G (min x 2)-min y 2*G (min y 2)| *Relaxation.cutoff ε x+
          (min y 2*G (min y 2))*|Relaxation.cutoff ε x-Relaxation.cutoff ε y| := by
        rw [abs_mul,abs_mul,abs_of_nonneg (Relaxation.cutoff_nonnegative ε x),abs_of_nonneg (hgm y hy)]
      _ ≤ ((2*K+M)*|x-y|)*1+(2*G 2)*((N:ℝ)*|x-y|) :=
        add_le_add (mul_le_mul hγ (Relaxation.cutoff_le_one ε x)
          (Relaxation.cutoff_nonnegative ε x) (by positivity))
          (mul_le_mul (hgb y hy) hχ (abs_nonneg _) (by positivity))
      _ = _ := by ring

end HarmonicMeasure.Contact
