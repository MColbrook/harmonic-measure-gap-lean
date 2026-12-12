module

public import HarmonicMeasure.SelfSimilarScales
public import HarmonicMeasure.SelfSimilarGeometry
public import HarmonicMeasure.SelfSimilarCylinders

@[expose] public section


/-!
# Actual ball/cylinder mass comparisons

The lower common-prefix gap is proved from compact separation. These bounds
refer to the genuine Euclidean/metric ball and the genuine coded measure;
no ultrametric or dimension formula is inserted as a hypothesis.
-/
noncomputable section
open Filter Set Function Metric MeasureTheory
open scoped NNReal ENNReal Topology
namespace HarmonicMeasure.SelfSimilar.SimilaritySystem
variable {I X : Type*} [Fintype I] [MetricSpace X] [Nontrivial X] [CompleteSpace X]
variable (S : SimilaritySystem I X)

theorem prefix_eq_of_dist_lt (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ i j : I, i ≠ j → ∀ u ∈ S.carrier, ∀ v ∈ S.carrier,
      δ ≤ dist (S.maps i u) (S.maps j v))
    (x y : ℕ → I) (n : ℕ)
    (hxy : dist (S.coding x) (S.coding y) < S.wordRadius x n*δ) :
    PiNat.res x n = PiNat.res y n := by
  classical
  by_contra heq
  have hex : ∃ k : ℕ, k < n ∧ x k ≠ y k := by
    by_contra hn
    push Not at hn
    exact heq (PiNat.res_eq_res.mpr fun k hk => hn k hk)
  let k := Nat.find hex
  have hk : k < n ∧ x k ≠ y k := Nat.find_spec hex
  have hp : PiNat.res x k = PiNat.res y k := by
    apply PiNat.res_eq_res.mpr
    intro j hj
    by_contra hjn
    exact Nat.find_min hex hj ⟨hj.trans hk.1, hjn⟩
  have hlo := S.coding_dist_ge_prefix_of_separation δ hsep x y k hp hk.2
  have hr := S.wordRadius_antitone x hk.1.le
  have hlo' : S.wordRadius x n*δ ≤ dist (S.coding x) (S.coding y) :=
    (mul_le_mul_of_nonneg_right hr hδ.le).trans hlo
  exact not_lt_of_ge hlo' hxy

variable [TopologicalSpace I] [DiscreteTopology I]
variable [MeasurableSpace I] [BorelSpace I] [MeasurableSpace X] [BorelSpace X]

/-- A small physical ball has no code outside the corresponding actual prefix. -/
theorem codedMeasure_ball_le_prefix (ν : Measure (ℕ → I))
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ i j : I, i ≠ j → ∀ u ∈ S.carrier, ∀ v ∈ S.carrier,
      δ ≤ dist (S.maps i u) (S.maps j v))
    (x : ℕ → I) (n : ℕ) {r : ℝ} (hr : r ≤ S.wordRadius x n*δ) :
    S.codedMeasure ν (ball (S.coding x) r) ≤
      ν {y | PiNat.res y n = PiNat.res x n} := by
  rw [codedMeasure, Measure.map_apply S.coding_continuous.measurable measurableSet_ball]
  apply measure_mono
  intro y hy
  have hd : dist (S.coding x) (S.coding y) < S.wordRadius x n*δ :=
    (by simpa only [mem_preimage,mem_ball,dist_comm] using hy :
      dist (S.coding x) (S.coding y)<r).trans_le hr
  exact (S.prefix_eq_of_dist_lt δ hδ hsep x y n hd).symm

/-- A cylinder of scale rho lies in a genuine ball of any radius above (diam+1)rho. -/
theorem prefix_le_codedMeasure_ball (ν : Measure (ℕ → I))
    (x : ℕ → I) (n : ℕ) {r : ℝ}
    (hr : S.wordRadius x n*(diam S.carrier+1) < r) :
    ν {y | PiNat.res y n = PiNat.res x n} ≤
      S.codedMeasure ν (ball (S.coding x) r) := by
  rw [codedMeasure, Measure.map_apply S.coding_continuous.measurable measurableSet_ball]
  apply measure_mono
  intro y hy
  have hd := S.coding_dist_le_prefix x y n hy.symm
  have hp := S.wordRadius_pos x n
  have hlt : dist (S.coding x) (S.coding y) < r := by
    change dist (S.coding x) (S.coding y) ≤ S.wordRadius x n*diam S.carrier at hd
    nlinarith
  simpa only [mem_preimage,mem_ball,dist_comm] using hlt

/-- Both constants are obtained from the genuine similarity system. -/
theorem exists_ball_cylinder_comparison (ν : Measure (ℕ → I)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (x : ℕ → I) (n : ℕ) (r : ℝ),
      (r ≤ S.wordRadius x n*δ →
        S.codedMeasure ν (ball (S.coding x) r) ≤ ν {y | PiNat.res y n=PiNat.res x n}) ∧
      (S.wordRadius x n*(diam S.carrier+1)<r →
        ν {y | PiNat.res y n=PiNat.res x n} ≤ S.codedMeasure ν (ball (S.coding x) r)) := by
  obtain ⟨δ,hδ,hsep⟩ := S.exists_uniform_separation
  exact ⟨δ,hδ,fun x n r =>
    ⟨fun hr => S.codedMeasure_ball_le_prefix ν δ hδ hsep x n hr,
     fun hr => S.prefix_le_codedMeasure_ball ν x n hr⟩⟩

end HarmonicMeasure.SelfSimilar.SimilaritySystem
