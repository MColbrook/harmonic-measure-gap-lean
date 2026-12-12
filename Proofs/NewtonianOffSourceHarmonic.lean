module

public import LaplacianCompactSource
public import NewtonianOffSource
public import NewtonianTranslated
public import HeatVacancyPDE

@[expose] public section


/-! Genuine classical harmonicity of the literal extended Newtonian
potential away from its compact source. This is derived from the exact
point-source divergence formula and actual differentiated source integrals;
no smooth representative or Weyl conclusion is postulated. -/
noncomputable section
open Filter Set MeasureTheory Metric InnerProductSpace
open scoped ContDiff Topology Laplacian
namespace HarmonicMeasure.Potential
set_option maxSynthPendingDepth 10
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

theorem cutNewtonianProfile_harmonic_outer (d : ℕ) {δ : ℝ} (hδ : 0<δ)
    (z : Euclidean d) (hz : 2*δ<‖z‖) : Δ (cutNewtonianProfile d δ) z=0 := by
  have he : cutNewtonianProfile d δ=ᶠ[𝓝 z] newtonianFundamental d := by
    filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds hz] with y hy
    exact cutNewtonianProfile_eq_outer d hδ y hy.le
  have hd : BMCompactPDE.classicalDivergence (gradient (cutNewtonianProfile d δ)) z=
      BMCompactPDE.classicalDivergence (gradient (newtonianFundamental d)) z := by
    unfold BMCompactPDE.classicalDivergence
    rw [(he.gradient).fderiv_eq]
  calc
    Δ (cutNewtonianProfile d δ) z=
        BMCompactPDE.classicalDivergence (gradient (cutNewtonianProfile d δ)) z :=
      (Heat.smooth_hessianTrace_eq_laplacian d (cutNewtonianProfile_contDiff d hδ) z).symm
    _=0 := hd.trans (classicalDivergence_gradient_newtonianFundamental d
      (norm_pos_iff.mp (by linarith)))

theorem cutNewtonianPotential_harmonic_separated (d : ℕ) {δ : ℝ} (hδ : 0<δ)
    (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    (K : Set (Euclidean d)) (hK : IsCompact K) (hμ : μ Kᶜ=0)
    (x : Euclidean d) (hsep : ∀ y∈K,2*δ<‖x-y‖) :
    Δ (cutNewtonianPotential d δ μ) x=0 := by
  have hF := (cutNewtonianProfile_contDiff d hδ).comp
    (contDiff_fst.sub contDiff_snd : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : Euclidean d × Euclidean d => p.1-p.2))
  have he := laplacian_compactSourcePotential d
    (fun p : Euclidean d × Euclidean d => cutNewtonianProfile d δ (p.1-p.2)) hF μ K hK hμ x
  change Δ (cutNewtonianPotential d δ μ) x=
    ∫ y,Δ (fun z => cutNewtonianProfile d δ (z-y)) x ∂μ at he
  rw [he]
  apply integral_eq_zero_of_ae
  filter_upwards [show ∀ᵐ y ∂μ,y∈K from ae_iff.mpr hμ] with y hy
  simpa only [sub_eq_add_neg,laplacian_translate,Pi.zero_apply] using
    cutNewtonianProfile_harmonic_outer d hδ (x-y) (hsep y hy)

theorem exists_separated_source_neighborhood (d : ℕ) (K : Set (Euclidean d))
    (hK : IsCompact K) (x : Euclidean d) (hx : x∉K) :
    ∃ δ : ℝ,0<δ ∧ ∃ U : Set (Euclidean d),IsOpen U ∧ x∈U ∧
      ∀ z∈U,∀ y∈K,2*δ<‖z-y‖ := by
  obtain ⟨a,ha,hball⟩ := Metric.isOpen_iff.mp hK.isClosed.isOpen_compl x hx
  have hsep : ∀ y∈K,a≤‖x-y‖ := by
    intro y hy
    apply le_of_not_gt
    intro hn
    have hyb : y∈ball x a := by simpa only [mem_ball,dist_eq_norm,norm_sub_rev] using hn
    exact hball hyb hy
  refine ⟨a/8,by positivity,ball x (a/2),isOpen_ball,mem_ball_self (by positivity),?_⟩
  intro z hz y hy
  have hz' : ‖x-z‖<a/2 := by simpa only [mem_ball,dist_eq_norm,norm_sub_rev] using hz
  have htri := norm_add_le (x-z) (z-y)
  have he : x-z+(z-y)=x-y := by abel
  rw [he] at htri
  linarith [hsep y hy]

theorem newtonianPotential_harmonic_off_source (d : ℕ) (hdim : 3≤d)
    (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    (K : Set (Euclidean d)) (hK : IsCompact K) (hμ : μ Kᶜ=0)
    (x : Euclidean d) (hx : x∉K) :
    Δ (fun z => (newtonianPotential d μ z).toReal) x=0 := by
  obtain ⟨δ,hδ,U,hU,hxU,hsep⟩ := exists_separated_source_neighborhood d K hK x hx
  have he : (fun z => (newtonianPotential d μ z).toReal)=ᶠ[𝓝 x] cutNewtonianPotential d δ μ := by
    filter_upwards [hU.mem_nhds hxU] with z hz
    exact (newtonianPotential_eq_of_separated d hdim hδ μ K hK hμ z
      (fun y hy => (hsep z hz y hy).le)).2.2
  rw [laplacian_eq_secondJetTrace,(he.fderiv (𝕜 := ℝ)).fderiv_eq,←laplacian_eq_secondJetTrace]
  exact cutNewtonianPotential_harmonic_separated d hδ μ K hK hμ x (hsep x hxU)

end HarmonicMeasure.Potential
