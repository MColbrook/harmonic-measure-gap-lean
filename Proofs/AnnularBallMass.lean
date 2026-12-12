module

public import AnnularStopping
public import LogarithmicRates

@[expose] public section


/-! Genuine small-ball mass lower bounds from actual first stopped cylinders.
The adjacent positive cylinder-mass ratio is the explicit Lemma2.3 input;
neither a small-ball lower estimate nor a logarithmic depth bound is assumed.
Actual coded probabilities and actual variable contractions are retained. -/
noncomputable section
open Filter MeasureTheory Set Metric
open HarmonicMeasure.SelfSimilar
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Annular

variable {I X : Type*} [Fintype I] [Nonempty I] [MetricSpace X] [Nontrivial X]
  [CompleteSpace X] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I] [MeasurableSpace X] [BorelSpace X]
variable (S : SimilaritySystem I X)

theorem actual_cylinder_mass_ge_power (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (p : ℝ) (hp : 0≤p)
    (hLower : ∀ i w,p*(S.codedMeasure ν).real (S.attractorCylinder w)≤
      (S.codedMeasure ν).real (S.attractorCylinder (i::w))) (w : List I) :
    p^w.length≤(S.codedMeasure ν).real (S.attractorCylinder w) := by
  induction w with
  | nil =>
    rw [actual_cylinder_mass_eq_prefix S ν []]
    simp [symbolicCylinder]
  | cons i w ih =>
    calc
      p^(i::w).length=p*p^w.length := by simp only [List.length_cons,pow_succ];ring
      _≤p*(S.codedMeasure ν).real (S.attractorCylinder w) := mul_le_mul_of_nonneg_left ih hp
      _≤_ := hLower i w

theorem actual_stop_index_log_bound (x : ℕ → I) {ρ : ℝ} (hρ : 0<ρ) (hρ1 : ρ<1) :
    (actualStopIndex S x ρ : ℝ)≤1+Real.log (1/ρ)/(-Real.log (S.maxRatio : ℝ)) := by
  let n := actualStopIndex S x ρ
  have hn : 0<n := actualStopIndex_pos S x hρ hρ1
  have hPrev := lt_wordRadius_before_actualStopIndex S x hρ (n-1) (by change n-1<n;omega)
  have hLog := actual_word_length_lt_log_scale S hρ (PiNat.res x (n-1)) hPrev
  rw [PiNat.res_length] at hLog
  have hN : (n : ℝ)=((n-1 : ℕ) : ℝ)+1 := by
    exact_mod_cast (Nat.sub_add_cancel (show 1≤n by omega)).symm
  change (n : ℝ)≤1+Real.log (1/ρ)/(-Real.log (S.maxRatio : ℝ))
  linarith only [hLog,hN]

theorem actual_cylinder_subset_ball (hDiam : diam S.attractor≤1) {ρ : ℝ} (hρ : 0<ρ)
    (w : List I) (hw : (S.wordRatio w : ℝ)≤ρ/2) (y : X) (hy : y∈S.attractorCylinder w) :
    S.attractorCylinder w⊆ball y ρ := by
  intro z hz
  have hDist := Metric.dist_le_diam_of_mem'
    (Metric.isBounded_iff_ediam_ne_top.mp (S.attractorCylinder_compact w).isBounded) hz hy
  rw [S.attractorCylinder_diam] at hDist
  have hRatio : (S.wordRatio w : ℝ)*diam S.attractor≤(S.wordRatio w : ℝ) :=
    mul_le_of_le_one_right (NNReal.coe_nonneg _) hDiam
  exact lt_of_le_of_lt (hDist.trans (hRatio.trans hw)) (by linarith)

theorem actual_stopped_ball_mass_ge_power (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hDiam : diam S.attractor≤1) (p : ℝ) (hp : 0≤p)
    (hLower : ∀ i w,p*(S.codedMeasure ν).real (S.attractorCylinder w)≤
      (S.codedMeasure ν).real (S.attractorCylinder (i::w)))
    (x : ℕ → I) {ρ : ℝ} (hρ : 0<ρ) :
    p^(actualStopIndex S x (ρ/2))≤(S.codedMeasure ν).real (ball (S.coding x) ρ) := by
  let w := actualStoppedWord S x (ρ/2)
  have hy : S.coding x∈S.attractorCylinder w := by
    rw [←S.attractor_inter_cylinderSet]
    refine ⟨⟨x,rfl⟩,(S.coding_mem_cylinder_iff x w).mpr ?_⟩
    simp only [w,actualStoppedWord,PiNat.res_length]
  have hSub : S.attractorCylinder w⊆ball (S.coding x) ρ :=
    actual_cylinder_subset_ball S hDiam hρ w
      (wordRadius_actualStopIndex_le S x (by positivity : 0<ρ/2)) (S.coding x) hy
  have hMass := (actual_cylinder_mass_ge_power S ν p hp hLower w).trans
    (measureReal_mono hSub (measure_ne_top (S.codedMeasure ν) _))
  simpa only [w,actualStoppedWord,PiNat.res_length] using hMass

theorem actual_small_ball_negativeLog_bound (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hDiam : diam S.attractor≤1) (p : ℝ) (hp : 0<p) (hp1 : p≤1)
    (hLower : ∀ i w,p*(S.codedMeasure ν).real (S.attractorCylinder w)≤
      (S.codedMeasure ν).real (S.attractorCylinder (i::w))) :
    ∃ B : ℝ,0≤B ∧ ∀ (x : ℕ → I) (ρ : ℝ),0<ρ → ρ<1 → 1≤HarmonicMeasure.Heat.logScale ρ →
      0<(S.codedMeasure ν).real (ball (S.coding x) ρ) ∧
      (-Real.log ((S.codedMeasure ν).real (ball (S.coding x) ρ)))/HarmonicMeasure.Heat.logScale ρ≤B := by
  let a := -Real.log (S.maxRatio : ℝ)
  let P := -Real.log p
  have ha : 0<a := neg_pos.mpr (Real.log_neg (maximal_contraction_real_pos S)
    (by exact_mod_cast S.maxRatio_lt_one))
  have hP : 0≤P := neg_nonneg.mpr (Real.log_nonpos hp.le hp1)
  have hLog2 : 0≤Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  let C := P*(1+Real.log 2/a)
  have hC : 0≤C := by dsimp only [C];positivity
  refine ⟨P/a+C,by positivity,?_⟩
  intro x ρ hρ hρ1 hL1
  let n := actualStopIndex S x (ρ/2)
  have hMass := actual_stopped_ball_mass_ge_power S ν hDiam p hp.le hLower x hρ
  have hMassPos : 0<(S.codedMeasure ν).real (ball (S.coding x) ρ) := (pow_pos hp n).trans_le hMass
  refine ⟨hMassPos,?_⟩
  have hN := actual_stop_index_log_bound S x (by positivity : 0<ρ/2) (by linarith : ρ/2<1)
  have heLog : Real.log (1/(ρ/2))=HarmonicMeasure.Heat.logScale ρ+Real.log 2 := by
    rw [HarmonicMeasure.Heat.logScale_eq_neg_log]
    have he : (1 : ℝ)/(ρ/2)=2/ρ := by field_simp
    rw [he,Real.log_div (by norm_num) hρ.ne']
    ring
  rw [heLog] at hN
  have hLogMass := Real.log_le_log (pow_pos hp n) hMass
  rw [Real.log_pow] at hLogMass
  have hNeg : -Real.log ((S.codedMeasure ν).real (ball (S.coding x) ρ))≤P*(n : ℝ) := by
    dsimp only [P]
    nlinarith only [hLogMass]
  have hScaled := mul_le_mul_of_nonneg_left hN hP
  have hCScale := mul_le_mul_of_nonneg_left hL1 hC
  have hIdentity : P*(1+(HarmonicMeasure.Heat.logScale ρ+Real.log 2)/a)=
      (P/a)*HarmonicMeasure.Heat.logScale ρ+C := by dsimp only [C];ring
  change (n : ℝ)≤1+(HarmonicMeasure.Heat.logScale ρ+Real.log 2)/a at hN
  change P*(n : ℝ)≤P*(1+(HarmonicMeasure.Heat.logScale ρ+Real.log 2)/a) at hScaled
  rw [hIdentity] at hScaled
  apply (div_le_iff₀ (by linarith : 0<HarmonicMeasure.Heat.logScale ρ)).mpr
  nlinarith only [hNeg,hScaled,hCScale]

end HarmonicMeasure.Annular
