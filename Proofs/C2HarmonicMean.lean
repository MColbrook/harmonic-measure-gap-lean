module

public import PDEFoundation.PDE.HarmonicDerivativeBounds
public import AnnularHarmonicBound

@[expose] public section


/-! Local mean values for genuine C2 harmonic functions. This adapts the
cutoff-patching proof in EllipticRegularityLean HarmonicMeanValueLocal,
commit 1e29da02bcc6e3c2359a5b8e0559e76d02ec4002 (Apache2.0;
Scott Armstrong, Tuomo Kuusi, Amelie Loher and contributors). Only C2 is
needed for the existing global mean-value theorem; no C-infinity regularity
is inserted as a premise for a C2 compactness limit. -/
noncomputable section
open Filter MeasureTheory Set PDE
open scoped ContDiff Topology
namespace HarmonicMeasure.Annular

theorem C2_cutoff_mul_of_contDiffOn {d : ℕ} {x : Vec d} {r R : ℝ} {v : Vec d → ℝ}
    (hr : 0≤r) (hrR : r<R) (hv : ContDiffOn ℝ 2 v (euclideanBall x R)) :
    ContDiff ℝ 2 (fun y => canonicalBallCutoff x r R y*v y) := by
  let φ := canonicalBallCutoff x r R
  let f : Vec d → ℝ := fun y => φ y*v y
  have hφ : ContDiff ℝ 2 φ := (canonicalBallCutoff_smooth x hr hrR).of_le (by norm_num)
  have hB := isOpen_euclideanBall x R
  have hT := (isClosed_tsupport φ).isOpen_compl
  have hinside : ContDiffOn ℝ 2 f (euclideanBall x R) := hφ.contDiffOn.mul hv
  have houtside : ContDiffOn ℝ 2 f ((tsupport φ)ᶜ) := by
    have hz : EqOn f (fun _ : Vec d => (0 : ℝ)) ((tsupport φ)ᶜ) := by
      intro y hy
      have hyφ : φ y=0 := image_eq_zero_of_notMem_tsupport hy
      simp [f,hyφ]
    exact (contDiffOn_congr hz).2 contDiffOn_const
  have hcover : euclideanBall x R ∪ (tsupport φ)ᶜ=univ := by
    ext y
    simp only [mem_union,mem_compl_iff,mem_univ,iff_true]
    by_cases hy : y∈tsupport φ
    · exact Or.inl (canonicalBallCutoff_tsupport_subset_outer hr hrR hy)
    · exact Or.inr hy
  exact contDiff_of_contDiffOn_union_of_isOpen hinside houtside hcover hB hT

theorem coordinateLaplacian_eq_of_eqOn_open {d : ℕ} {f g : Vec d → ℝ}
    {U : Set (Vec d)} (hU : IsOpen U) (hfg : EqOn f g U) {x : Vec d} (hx : x∈U) :
    euclideanCoordLaplacian f x=euclideanCoordLaplacian g x := by
  have he : f=ᶠ[𝓝 x] g := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hfg hy
  unfold euclideanCoordLaplacian
  apply Finset.sum_congr rfl
  intro i _
  unfold euclideanCoordSecondDeriv euclideanCoordDeriv
  have hd : (fun y => fderiv ℝ f y (basisVec i))=ᶠ[𝓝 x]
      (fun y => fderiv ℝ g y (basisVec i)) :=
    (he.fderiv (𝕜 := ℝ)).fun_comp (fun L => L (basisVec i))
  rw [hd.fderiv_eq]

theorem local_C2_harmonic_mean {d : ℕ} (hd : 2≤d) {v : Vec d → ℝ}
    {x : Vec d} {R s : ℝ} (hv : ContDiffOn ℝ 2 v (euclideanBall x R))
    (hharm : ∀ y∈euclideanBall x R,euclideanCoordLaplacian v y=0)
    (hs : 0<s) (hsR : s<R) : integralAverage (euclideanBall x s) v=v x := by
  let t : ℝ := (s+R)/2
  have hst : s<t := by dsimp [t];linarith
  have htR : t<R := by dsimp [t];linarith
  have ht0 : 0≤t := (hs.trans hst).le
  let w : Vec d → ℝ := fun y => canonicalBallCutoff x t R y*v y
  have hw : ContDiff ℝ 2 w := C2_cutoff_mul_of_contDiffOn ht0 htR hv
  have hEq : EqOn w v (euclideanBall x t) := by
    intro y hy
    change canonicalBallCutoff x t R y*v y=v y
    rw [canonicalBallCutoff_eq_one_on_inner ht0 htR hy,one_mul]
  have hwharm : ∀ y∈euclideanBall x t,euclideanCoordLaplacian w y=0 := by
    intro y hy
    rw [coordinateLaplacian_eq_of_eqOn_open (isOpen_euclideanBall x t) hEq hy]
    exact hharm y (euclideanBall_mono ht0 htR.le hy)
  haveI : NeZero d := ⟨by omega⟩
  have hm := integralAverage_euclideanBall_eq_center_of_harmonic hd hw
    (hs.trans hst) hwharm hs hst
  have hae : w=ᵐ[volumeOn (euclideanBall x s)] v := by
    filter_upwards [ae_restrict_mem (isOpen_euclideanBall x s).measurableSet] with y hy
    exact hEq (euclideanBall_mono hs.le hst.le hy)
  rw [←integralAverage_congr_ae hae]
  exact hm.trans (hEq (center_mem_euclideanBall x (hs.trans hst)))

theorem local_continuous_integrable_ball {d : ℕ} (f : Vec d → ℝ)
    (x : Vec d) (R r : ℝ) (hr : 0≤r) (hrR : r<R)
    (hf : ContinuousOn f (euclideanBall x R)) :
    IntegrableOn f (euclideanBall x r) volume := by
  have hsub : euclideanClosedBall x r⊆euclideanBall x R := by
    intro z hz
    exact (mem_euclideanBall_iff_vecEuclideanNorm_lt (hr.trans_lt hrR)).mpr
      (((mem_euclideanClosedBall_iff_vecEuclideanNorm_le hr).mp hz).trans_lt hrR)
  have hi : IntegrableOn f (euclideanClosedBall x r) volume := ContinuousOn.integrableOn_compact (isCompact_euclideanClosedBall x hr) (hf.mono hsub)
  apply hi.mono_set
  intro z hz
  change euclideanSqDist z x≤r^2
  exact le_of_lt hz

end HarmonicMeasure.Annular
